module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S071.Data

/-! Terminal root 16. The kernel checks every transition on 155,163 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S071
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds32_0 : Block.ok 16 data32_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds31_0 : Block.ok 16 data31_0 :=
  Block.pass (b := data32_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_1 : Block.ok 16 data30_1 :=
  Block.pass (b := (Block.part data31_0 454 636)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 454 636 (by decide +kernel))

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 454)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 454 (by decide +kernel))

theorem holds29_2 : Block.ok 16 data29_2 :=
  Block.pass (b := (Block.part data30_1 1114 1580)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_1 1114 1580 (by decide +kernel))

theorem holds29_1 : Block.ok 16 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_0 1917 777) (Block.part data30_1 0 1114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 1917 777 (by decide +kernel)) (Block.ok.part holds30_1 0 1114 (by decide +kernel)))

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 1917)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 1917 (by decide +kernel))

theorem holds28_3 : Block.ok 16 data28_3 :=
  Block.pass (b := (Block.part data29_2 1354 2581)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_2 1354 2581 (by decide +kernel))

theorem holds28_2 : Block.ok 16 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_1 2318 1617) (Block.part data29_2 0 1354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 2318 1617 (by decide +kernel)) (Block.ok.part holds29_2 0 1354 (by decide +kernel)))

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 3165 770) (Block.part data29_1 0 2318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 3165 770 (by decide +kernel)) (Block.ok.part holds29_1 0 2318 (by decide +kernel)))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 3165)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 3165 (by decide +kernel))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.part data28_3 1286 2504)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_3 1286 2504 (by decide +kernel))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_2 1517 2273) (Block.part data28_3 0 1286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 1517 2273 (by decide +kernel)) (Block.ok.part holds28_3 0 1286 (by decide +kernel)))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_1 2147 1643) (Block.part data28_2 0 1517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 2147 1643 (by decide +kernel)) (Block.ok.part holds28_2 0 1517 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_0 2893 896) (Block.part data28_1 0 2147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 2893 896 (by decide +kernel)) (Block.ok.part holds28_1 0 2147 (by decide +kernel)))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 2893)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 2893 (by decide +kernel))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.part data27_4 911 2558)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_4 911 2558 (by decide +kernel))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_3 360 3109) (Block.part data27_4 0 911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 360 3109 (by decide +kernel)) (Block.ok.part holds27_4 0 911 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 3358 111) (Block.add data27_2 (Block.part data27_3 0 360)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 3358 111 (by decide +kernel)) (Block.ok.add holds27_2 (Block.ok.part holds27_3 0 360 (by decide +kernel))))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 3299 170) (Block.part data27_1 0 3358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3299 170 (by decide +kernel)) (Block.ok.part holds27_1 0 3358 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 3299)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 3299 (by decide +kernel))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.part data26_4 808 2959)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_4 808 2959 (by decide +kernel))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_3 1136 2631) (Block.part data26_4 0 808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 1136 2631 (by decide +kernel)) (Block.ok.part holds26_4 0 808 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 573 3194) (Block.part data26_3 0 1136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 573 3194 (by decide +kernel)) (Block.ok.part holds26_3 0 1136 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 147 3620) (Block.part data26_2 0 573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 147 3620 (by decide +kernel)) (Block.ok.part holds26_2 0 573 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 147 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.part data25_4 403 3182)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_4 403 3182 (by decide +kernel))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 1072 2513) (Block.part data25_4 0 403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 1072 2513 (by decide +kernel)) (Block.ok.part holds25_4 0 403 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 750 2834) (Block.part data25_3 0 1072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 750 2834 (by decide +kernel)) (Block.ok.part holds25_3 0 1072 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 74 3511) (Block.part data25_2 0 750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 74 3511 (by decide +kernel)) (Block.ok.part holds25_2 0 750 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 74))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 74 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.part data24_4 292 3040)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 292 3040 (by decide +kernel))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 881 2450) (Block.part data24_4 0 292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 881 2450 (by decide +kernel)) (Block.ok.part holds24_4 0 292 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 1708 1624) (Block.part data24_3 0 881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1708 1624 (by decide +kernel)) (Block.ok.part holds24_3 0 881 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 2024 1307) (Block.part data24_2 0 1708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2024 1307 (by decide +kernel)) (Block.ok.part holds24_2 0 1708 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2263 1068) (Block.part data24_1 0 2024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2263 1068 (by decide +kernel)) (Block.ok.part holds24_1 0 2024 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2263)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2263 (by decide +kernel))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.part data23_5 505 3075)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_5 505 3075 (by decide +kernel))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 1282 2298) (Block.part data23_5 0 505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1282 2298 (by decide +kernel)) (Block.ok.part holds23_5 0 505 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 2320 1260) (Block.part data23_4 0 1282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2320 1260 (by decide +kernel)) (Block.ok.part holds23_4 0 1282 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 3110 470) (Block.part data23_3 0 2320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3110 470 (by decide +kernel)) (Block.ok.part holds23_3 0 2320 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part data23_2 358 2752)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 358 2752 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1005 2575) (Block.part data23_2 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1005 2575 (by decide +kernel)) (Block.ok.part holds23_2 0 358 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 1815 1765) (Block.part data23_1 0 1005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 1815 1765 (by decide +kernel)) (Block.ok.part holds23_1 0 1005 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1815)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1815 (by decide +kernel))
