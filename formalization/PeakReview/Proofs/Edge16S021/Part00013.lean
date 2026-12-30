module

public import PeakReview.Proofs.Edge16S021.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,432 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.part data26_19 328 3289)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_19 328 3289 (by decide +kernel))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part data26_18 1222 2727) (Block.part data26_19 0 328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 1222 2727 (by decide +kernel)) (Block.ok.part holds26_19 0 328 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part data26_17 2336 1614) (Block.part data26_18 0 1222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 2336 1614 (by decide +kernel)) (Block.ok.part holds26_18 0 1222 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part data26_16 3410 539) (Block.part data26_17 0 2336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 3410 539 (by decide +kernel)) (Block.ok.part holds26_17 0 2336 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.part data26_16 387 3023)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_16 387 3023 (by decide +kernel))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part data26_15 1190 2759) (Block.part data26_16 0 387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 1190 2759 (by decide +kernel)) (Block.ok.part holds26_16 0 387 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_14 2050 1899) (Block.part data26_15 0 1190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 2050 1899 (by decide +kernel)) (Block.ok.part holds26_15 0 1190 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_13 3050 900) (Block.part data26_14 0 2050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 3050 900 (by decide +kernel)) (Block.ok.part holds26_14 0 2050 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.part data26_13 184 2866)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_13 184 2866 (by decide +kernel))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_12 1369 2580) (Block.part data26_13 0 184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 1369 2580 (by decide +kernel)) (Block.ok.part holds26_13 0 184 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_11 2885 1064) (Block.part data26_12 0 1369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 2885 1064 (by decide +kernel)) (Block.ok.part holds26_12 0 1369 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.part data26_11 605 2280)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_11 605 2280 (by decide +kernel))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_10 1884 2066) (Block.part data26_11 0 605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 1884 2066 (by decide +kernel)) (Block.ok.part holds26_11 0 605 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_9 3191 758) (Block.part data26_10 0 1884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 3191 758 (by decide +kernel)) (Block.ok.part holds26_10 0 1884 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.part data26_9 729 2462)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_9 729 2462 (by decide +kernel))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_8 2133 1816) (Block.part data26_9 0 729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 2133 1816 (by decide +kernel)) (Block.ok.part holds26_9 0 729 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_7 3546 403) (Block.part data26_8 0 2133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 3546 403 (by decide +kernel)) (Block.ok.part holds26_8 0 2133 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.part data26_7 890 2656)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_7 890 2656 (by decide +kernel))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_6 2044 1906) (Block.part data26_7 0 890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 2044 1906 (by decide +kernel)) (Block.ok.part holds26_7 0 890 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_5 3123 826) (Block.part data26_6 0 2044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 3123 826 (by decide +kernel)) (Block.ok.part holds26_6 0 2044 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.part data26_5 247 2876)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_5 247 2876 (by decide +kernel))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_4 1609 2340) (Block.part data26_5 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 1609 2340 (by decide +kernel)) (Block.ok.part holds26_5 0 247 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_3 2702 1248) (Block.part data26_4 0 1609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 2702 1248 (by decide +kernel)) (Block.ok.part holds26_4 0 1609 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_2 3690 259) (Block.part data26_3 0 2702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 3690 259 (by decide +kernel)) (Block.ok.part holds26_3 0 2702 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.part data26_2 1139 2551)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 1139 2551 (by decide +kernel))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_1 2613 1336) (Block.part data26_2 0 1139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 2613 1336 (by decide +kernel)) (Block.ok.part holds26_2 0 1139 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_0 3880 69) (Block.part data26_1 0 2613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 3880 69 (by decide +kernel)) (Block.ok.part holds26_1 0 2613 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.part data26_0 1674 2206)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 1674 2206 (by decide +kernel))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1674)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1674 (by decide +kernel))

theorem holds24_41 : Block.ok 16 data24_41 :=
  Block.pass (b := (Block.add (Block.part data25_38 3162 843) data25_39)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_38 3162 843 (by decide +kernel)) holds25_39)

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part data25_37 2208 1796) (Block.part data25_38 0 3162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_37 2208 1796 (by decide +kernel)) (Block.ok.part holds25_38 0 3162 (by decide +kernel)))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part data25_36 1147 2858) (Block.part data25_37 0 2208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_36 1147 2858 (by decide +kernel)) (Block.ok.part holds25_37 0 2208 (by decide +kernel)))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part data25_35 311 3693) (Block.part data25_36 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_35 311 3693 (by decide +kernel)) (Block.ok.part holds25_36 0 1147 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part data25_33 3651 353) (Block.add data25_34 (Block.part data25_35 0 311)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_33 3651 353 (by decide +kernel)) (Block.ok.add holds25_34 (Block.ok.part holds25_35 0 311 (by decide +kernel))))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part data25_32 3144 861) (Block.part data25_33 0 3651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 3144 861 (by decide +kernel)) (Block.ok.part holds25_33 0 3651 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part data25_31 2691 1313) (Block.part data25_32 0 3144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 2691 1313 (by decide +kernel)) (Block.ok.part holds25_32 0 3144 (by decide +kernel)))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part data25_30 2420 1585) (Block.part data25_31 0 2691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_30 2420 1585 (by decide +kernel)) (Block.ok.part holds25_31 0 2691 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part data25_29 2277 1727) (Block.part data25_30 0 2420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 2277 1727 (by decide +kernel)) (Block.ok.part holds25_30 0 2420 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part data25_28 2044 1961) (Block.part data25_29 0 2277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 2044 1961 (by decide +kernel)) (Block.ok.part holds25_29 0 2277 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part data25_27 2005 1999) (Block.part data25_28 0 2044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 2005 1999 (by decide +kernel)) (Block.ok.part holds25_28 0 2044 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part data25_26 2048 1957) (Block.part data25_27 0 2005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 2048 1957 (by decide +kernel)) (Block.ok.part holds25_27 0 2005 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_25 2136 1868) (Block.part data25_26 0 2048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 2136 1868 (by decide +kernel)) (Block.ok.part holds25_26 0 2048 (by decide +kernel)))
