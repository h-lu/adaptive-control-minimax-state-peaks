module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S068.Data

/-! Terminal root 16. The kernel checks every transition on 161,577 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S068
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 1987 2036)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 1987 2036 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 1987)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 1987 (by decide +kernel))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.part data27_1 904 2579)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 904 2579 (by decide +kernel))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 1990 1492) (Block.part data27_1 0 904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 1990 1492 (by decide +kernel)) (Block.ok.part holds27_1 0 904 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1990)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1990 (by decide +kernel))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 2353 385) data26_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 2353 385 (by decide +kernel)) holds26_2)

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2138 600) (Block.part data26_1 0 2353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2138 600 (by decide +kernel)) (Block.ok.part holds26_1 0 2353 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2138)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2138 (by decide +kernel))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2393 439) data25_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2393 439 (by decide +kernel)) holds25_2)

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2074 758) (Block.part data25_1 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2074 758 (by decide +kernel)) (Block.ok.part holds25_1 0 2393 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2074)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2074 (by decide +kernel))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 2425 497) data24_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2425 497 (by decide +kernel)) holds24_2)

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 1989 933) (Block.part data24_1 0 2425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 1989 933 (by decide +kernel)) (Block.ok.part holds24_1 0 2425 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1989)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1989 (by decide +kernel))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.part data23_2 1759 2265)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 1759 2265 (by decide +kernel))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_1 3148 876) (Block.part data23_2 0 1759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3148 876 (by decide +kernel)) (Block.ok.part holds23_2 0 1759 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part data23_1 507 2641)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 507 2641 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_0 2436 1588) (Block.part data23_1 0 507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2436 1588 (by decide +kernel)) (Block.ok.part holds23_1 0 507 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.part data23_0 935 1501)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 935 1501 (by decide +kernel))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 935)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 935 (by decide +kernel))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.part data22_5 1815 1981)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 1815 1981 (by decide +kernel))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_4 3274 521) (Block.part data22_5 0 1815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3274 521 (by decide +kernel)) (Block.ok.part holds22_5 0 1815 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.part data22_4 771 2503)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 771 2503 (by decide +kernel))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_3 2276 1519) (Block.part data22_4 0 771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2276 1519 (by decide +kernel)) (Block.ok.part holds22_4 0 771 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_2 3681 115) (Block.part data22_3 0 2276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3681 115 (by decide +kernel)) (Block.ok.part holds22_3 0 2276 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.part data22_2 1545 2136)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 1545 2136 (by decide +kernel))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_1 3274 521) (Block.part data22_2 0 1545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3274 521 (by decide +kernel)) (Block.ok.part holds22_2 0 1545 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.part data22_1 1360 1914)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 1360 1914 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_0 3283 512) (Block.part data22_1 0 1360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3283 512 (by decide +kernel)) (Block.ok.part holds22_1 0 1360 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.part data22_0 1560 1723)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 1560 1723 (by decide +kernel))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 1560)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 1560 (by decide +kernel))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.part data21_10 1800 2067)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 1800 2067 (by decide +kernel))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_9 3423 444) (Block.part data21_10 0 1800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3423 444 (by decide +kernel)) (Block.ok.part holds21_10 0 1800 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.part data21_9 1101 2322)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 1101 2322 (by decide +kernel))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_8 2645 1222) (Block.part data21_9 0 1101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2645 1222 (by decide +kernel)) (Block.ok.part holds21_9 0 1101 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.part data21_8 138 2507)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 138 2507 (by decide +kernel))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_7 1696 2170) (Block.part data21_8 0 138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1696 2170 (by decide +kernel)) (Block.ok.part holds21_8 0 138 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_6 3340 527) (Block.part data21_7 0 1696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3340 527 (by decide +kernel)) (Block.ok.part holds21_7 0 1696 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.part data21_6 983 2357)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 983 2357 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_5 2568 1299) (Block.part data21_6 0 983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2568 1299 (by decide +kernel)) (Block.ok.part holds21_6 0 983 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.part data21_5 424 2144)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 424 2144 (by decide +kernel))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_4 2067 1800) (Block.part data21_5 0 424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2067 1800 (by decide +kernel)) (Block.ok.part holds21_5 0 424 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_3 3782 84) (Block.part data21_4 0 2067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3782 84 (by decide +kernel)) (Block.ok.part holds21_4 0 2067 (by decide +kernel)))
