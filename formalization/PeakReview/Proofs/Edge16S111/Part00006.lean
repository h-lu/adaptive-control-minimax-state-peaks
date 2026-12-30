module

public import PeakReview.Proofs.Edge16S111S000.Part00003
public import PeakReview.Proofs.Edge16S111S001.Part00003
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S111.Data

/-! Terminal root 16. The kernel checks every transition on 167,903 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds27_35 : Block.ok 16 data27_35 :=
  Block.pass (b := (Block.part Edge16S111S001.data0_12 801 3120)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S111S001.holds0_12 801 3120 (by decide +kernel))

theorem holds27_34 : Block.ok 16 data27_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S001.data0_11 2081 1840) (Block.part Edge16S111S001.data0_12 0 801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S001.holds0_11 2081 1840 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_12 0 801 (by decide +kernel)))

theorem holds27_33 : Block.ok 16 data27_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S001.data0_10 3189 732) (Block.part Edge16S111S001.data0_11 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S001.holds0_10 3189 732 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_11 0 2081 (by decide +kernel)))

theorem holds27_32 : Block.ok 16 data27_32 :=
  Block.pass (b := (Block.part Edge16S111S001.data0_10 782 2407)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S111S001.holds0_10 782 2407 (by decide +kernel))

theorem holds27_31 : Block.ok 16 data27_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S001.data0_9 2708 1213) (Block.part Edge16S111S001.data0_10 0 782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S001.holds0_9 2708 1213 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_10 0 782 (by decide +kernel)))

theorem holds27_30 : Block.ok 16 data27_30 :=
  Block.pass (b := (Block.part Edge16S111S001.data0_9 864 1844)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S111S001.holds0_9 864 1844 (by decide +kernel))

theorem holds27_29 : Block.ok 16 data27_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S001.data0_8 2368 1553) (Block.part Edge16S111S001.data0_9 0 864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S001.holds0_8 2368 1553 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_9 0 864 (by decide +kernel)))

theorem holds27_28 : Block.ok 16 data27_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S001.data0_7 3585 336) (Block.part Edge16S111S001.data0_8 0 2368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S001.holds0_7 3585 336 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_8 0 2368 (by decide +kernel)))

theorem holds27_27 : Block.ok 16 data27_27 :=
  Block.pass (b := (Block.part Edge16S111S001.data0_7 1036 2549)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S111S001.holds0_7 1036 2549 (by decide +kernel))

theorem holds27_26 : Block.ok 16 data27_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S001.data0_6 2341 1580) (Block.part Edge16S111S001.data0_7 0 1036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S001.holds0_6 2341 1580 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_7 0 1036 (by decide +kernel)))

theorem holds27_25 : Block.ok 16 data27_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S001.data0_5 3322 599) (Block.part Edge16S111S001.data0_6 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S001.holds0_5 3322 599 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_6 0 2341 (by decide +kernel)))

theorem holds27_24 : Block.ok 16 data27_24 :=
  Block.pass (b := (Block.part Edge16S111S001.data0_5 373 2949)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S111S001.holds0_5 373 2949 (by decide +kernel))

theorem holds27_23 : Block.ok 16 data27_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S001.data0_4 1224 2697) (Block.part Edge16S111S001.data0_5 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S001.holds0_4 1224 2697 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_5 0 373 (by decide +kernel)))

theorem holds27_22 : Block.ok 16 data27_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S001.data0_3 2096 1825) (Block.part Edge16S111S001.data0_4 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S001.holds0_3 2096 1825 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_4 0 1224 (by decide +kernel)))

theorem holds27_21 : Block.ok 16 data27_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S001.data0_2 3305 616) (Block.part Edge16S111S001.data0_3 0 2096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S001.holds0_2 3305 616 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_3 0 2096 (by decide +kernel)))

theorem holds27_20 : Block.ok 16 data27_20 :=
  Block.pass (b := (Block.part Edge16S111S001.data0_2 713 2592)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S111S001.holds0_2 713 2592 (by decide +kernel))

theorem holds27_19 : Block.ok 16 data27_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S001.data0_1 1979 1942) (Block.part Edge16S111S001.data0_2 0 713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S001.holds0_1 1979 1942 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_2 0 713 (by decide +kernel)))

theorem holds27_18 : Block.ok 16 data27_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S001.data0_0 3283 637) (Block.part Edge16S111S001.data0_1 0 1979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S001.holds0_0 3283 637 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_1 0 1979 (by decide +kernel)))

theorem holds27_17 : Block.ok 16 data27_17 :=
  Block.pass (b := (Block.part Edge16S111S001.data0_0 499 2784)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S111S001.holds0_0 499 2784 (by decide +kernel))

theorem holds27_16 : Block.ok 16 data27_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_12 1517 2404) (Block.part Edge16S111S001.data0_0 0 499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_12 1517 2404 (by decide +kernel)) (Block.ok.part Edge16S111S001.holds0_0 0 499 (by decide +kernel)))

theorem holds27_15 : Block.ok 16 data27_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_11 2343 1578) (Block.part Edge16S111S000.data0_12 0 1517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_11 2343 1578 (by decide +kernel)) (Block.ok.part Edge16S111S000.holds0_12 0 1517 (by decide +kernel)))

theorem holds27_14 : Block.ok 16 data27_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_10 2910 1011) (Block.part Edge16S111S000.data0_11 0 2343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_10 2910 1011 (by decide +kernel)) (Block.ok.part Edge16S111S000.holds0_11 0 2343 (by decide +kernel)))

theorem holds27_13 : Block.ok 16 data27_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_9 3892 29) (Block.part Edge16S111S000.data0_10 0 2910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_9 3892 29 (by decide +kernel)) (Block.ok.part Edge16S111S000.holds0_10 0 2910 (by decide +kernel)))

theorem holds27_12 : Block.ok 16 data27_12 :=
  Block.pass (b := (Block.part Edge16S111S000.data0_9 1066 2826)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S111S000.holds0_9 1066 2826 (by decide +kernel))

theorem holds27_11 : Block.ok 16 data27_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_8 2180 1741) (Block.part Edge16S111S000.data0_9 0 1066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_8 2180 1741 (by decide +kernel)) (Block.ok.part Edge16S111S000.holds0_9 0 1066 (by decide +kernel)))

theorem holds27_10 : Block.ok 16 data27_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_7 3434 487) (Block.part Edge16S111S000.data0_8 0 2180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_7 3434 487 (by decide +kernel)) (Block.ok.part Edge16S111S000.holds0_8 0 2180 (by decide +kernel)))

theorem holds27_9 : Block.ok 16 data27_9 :=
  Block.pass (b := (Block.part Edge16S111S000.data0_7 511 2923)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S111S000.holds0_7 511 2923 (by decide +kernel))

theorem holds27_8 : Block.ok 16 data27_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_6 1372 2548) (Block.part Edge16S111S000.data0_7 0 511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_6 1372 2548 (by decide +kernel)) (Block.ok.part Edge16S111S000.holds0_7 0 511 (by decide +kernel)))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_5 2033 1888) (Block.part Edge16S111S000.data0_6 0 1372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_5 2033 1888 (by decide +kernel)) (Block.ok.part Edge16S111S000.holds0_6 0 1372 (by decide +kernel)))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_4 2782 1139) (Block.part Edge16S111S000.data0_5 0 2033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_4 2782 1139 (by decide +kernel)) (Block.ok.part Edge16S111S000.holds0_5 0 2033 (by decide +kernel)))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_3 3480 441) (Block.part Edge16S111S000.data0_4 0 2782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_3 3480 441 (by decide +kernel)) (Block.ok.part Edge16S111S000.holds0_4 0 2782 (by decide +kernel)))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.part Edge16S111S000.data0_3 358 3122)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S111S000.holds0_3 358 3122 (by decide +kernel))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_2 1149 2772) (Block.part Edge16S111S000.data0_3 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_2 1149 2772 (by decide +kernel)) (Block.ok.part Edge16S111S000.holds0_3 0 358 (by decide +kernel)))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_1 1944 1977) (Block.part Edge16S111S000.data0_2 0 1149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_1 1944 1977 (by decide +kernel)) (Block.ok.part Edge16S111S000.holds0_2 0 1149 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S111S000.data0_0 2954 966) (Block.part Edge16S111S000.data0_1 0 1944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S111S000.holds0_0 2954 966 (by decide +kernel)) (Block.ok.part Edge16S111S000.holds0_1 0 1944 (by decide +kernel)))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part Edge16S111S000.data0_0 0 2954)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S111S000.holds0_0 0 2954 (by decide +kernel))

theorem holds26_39 : Block.ok 16 data26_39 :=
  Block.pass (b := (Block.part data27_35 26 3968)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_35 26 3968 (by decide +kernel))

theorem holds26_38 : Block.ok 16 data26_38 :=
  Block.pass (b := (Block.add (Block.part data27_34 554 3440) (Block.part data27_35 0 26))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_34 554 3440 (by decide +kernel)) (Block.ok.part holds27_35 0 26 (by decide +kernel)))

theorem holds26_37 : Block.ok 16 data26_37 :=
  Block.pass (b := (Block.add (Block.part data27_33 736 3258) (Block.part data27_34 0 554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_33 736 3258 (by decide +kernel)) (Block.ok.part holds27_34 0 554 (by decide +kernel)))

theorem holds26_36 : Block.ok 16 data26_36 :=
  Block.pass (b := (Block.add (Block.part data27_32 859 3134) (Block.part data27_33 0 736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_32 859 3134 (by decide +kernel)) (Block.ok.part holds27_33 0 736 (by decide +kernel)))

theorem holds26_35 : Block.ok 16 data26_35 :=
  Block.pass (b := (Block.add (Block.part data27_31 1721 2273) (Block.part data27_32 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_31 1721 2273 (by decide +kernel)) (Block.ok.part holds27_32 0 859 (by decide +kernel)))

theorem holds26_34 : Block.ok 16 data26_34 :=
  Block.pass (b := (Block.add (Block.part data27_30 2702 1292) (Block.part data27_31 0 1721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_30 2702 1292 (by decide +kernel)) (Block.ok.part holds27_31 0 1721 (by decide +kernel)))
