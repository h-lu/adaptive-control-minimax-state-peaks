module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S052.Data

/-! Terminal root 16. The kernel checks every transition on 160,665 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S052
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

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.part data29_0 194 387)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 194 387 (by decide +kernel))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 194)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 194 (by decide +kernel))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_0 2151 45) data28_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 2151 45 (by decide +kernel)) holds28_1)

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 876 1275)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 876 1275 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 876)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 876 (by decide +kernel))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.part data27_2 683 2861)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 683 2861 (by decide +kernel))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_1 1985 1558) (Block.part data27_2 0 683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 1985 1558 (by decide +kernel)) (Block.ok.part holds27_2 0 683 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.part data27_1 163 1822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 163 1822 (by decide +kernel))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_0 2314 1229) (Block.part data27_1 0 163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 2314 1229 (by decide +kernel)) (Block.ok.part holds27_1 0 163 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part data27_0 1476 838)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1476 838 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1476)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1476 (by decide +kernel))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_4 2610 758) data26_5)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 2610 758 (by decide +kernel)) holds26_5)

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_3 2114 1254) (Block.part data26_4 0 2610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 2114 1254 (by decide +kernel)) (Block.ok.part holds26_4 0 2610 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_2 2432 936) (Block.part data26_3 0 2114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2432 936 (by decide +kernel)) (Block.ok.part holds26_3 0 2114 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.part data26_2 96 2336)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 96 2336 (by decide +kernel))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 1424 1944) (Block.part data26_2 0 96))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1424 1944 (by decide +kernel)) (Block.ok.part holds26_2 0 96 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2595 773) (Block.part data26_1 0 1424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2595 773 (by decide +kernel)) (Block.ok.part holds26_1 0 1424 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2595)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2595 (by decide +kernel))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.part data25_6 613 3118)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_6 613 3118 (by decide +kernel))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_5 1154 2577) (Block.part data25_6 0 613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1154 2577 (by decide +kernel)) (Block.ok.part holds25_6 0 613 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_4 1801 1930) (Block.part data25_5 0 1154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1801 1930 (by decide +kernel)) (Block.ok.part holds25_5 0 1154 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_3 3083 648) (Block.part data25_4 0 1801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 3083 648 (by decide +kernel)) (Block.ok.part holds25_4 0 1801 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.part data25_3 380 2703)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 380 2703 (by decide +kernel))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 1304 2427) (Block.part data25_3 0 380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 1304 2427 (by decide +kernel)) (Block.ok.part holds25_3 0 380 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2276 1455) (Block.part data25_2 0 1304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2276 1455 (by decide +kernel)) (Block.ok.part holds25_2 0 1304 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2942 788) (Block.part data25_1 0 2276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2942 788 (by decide +kernel)) (Block.ok.part holds25_1 0 2276 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2942)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2942 (by decide +kernel))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.part data24_8 341 3481)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_8 341 3481 (by decide +kernel))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_7 737 3084) (Block.part data24_8 0 341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 737 3084 (by decide +kernel)) (Block.ok.part holds24_8 0 341 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_6 1178 2643) (Block.part data24_7 0 737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1178 2643 (by decide +kernel)) (Block.ok.part holds24_7 0 737 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_5 1979 1843) (Block.part data24_6 0 1178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1979 1843 (by decide +kernel)) (Block.ok.part holds24_6 0 1178 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_4 3087 734) (Block.part data24_5 0 1979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 3087 734 (by decide +kernel)) (Block.ok.part holds24_5 0 1979 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.part data24_4 546 2541)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 546 2541 (by decide +kernel))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_3 1819 2002) (Block.part data24_4 0 546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1819 2002 (by decide +kernel)) (Block.ok.part holds24_4 0 546 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 3067 755) (Block.part data24_3 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 3067 755 (by decide +kernel)) (Block.ok.part holds24_3 0 1819 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.part data24_2 416 2651)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_2 416 2651 (by decide +kernel))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 1542 2279) (Block.part data24_2 0 416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1542 2279 (by decide +kernel)) (Block.ok.part holds24_2 0 416 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2655 1166) (Block.part data24_1 0 1542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2655 1166 (by decide +kernel)) (Block.ok.part holds24_1 0 1542 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2655)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2655 (by decide +kernel))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.part data23_11 48 3696)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_11 48 3696 (by decide +kernel))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_10 412 3331) (Block.part data23_11 0 48))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 412 3331 (by decide +kernel)) (Block.ok.part holds23_11 0 48 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_9 584 3160) (Block.part data23_10 0 412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 584 3160 (by decide +kernel)) (Block.ok.part holds23_10 0 412 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_8 996 2747) (Block.part data23_9 0 584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 996 2747 (by decide +kernel)) (Block.ok.part holds23_9 0 584 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_7 1563 2181) (Block.part data23_8 0 996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1563 2181 (by decide +kernel)) (Block.ok.part holds23_8 0 996 (by decide +kernel)))
