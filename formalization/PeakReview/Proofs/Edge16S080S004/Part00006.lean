module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S080S004.Data

/-! Terminal root 16. The kernel checks every transition on 158,799 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_0 2313 578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 2313 578 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_0 1868 445)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1868 445 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_0 1475 393)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1475 393 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_0 1100 375)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1100 375 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_0 778 322)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 778 322 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 418 360)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 418 360 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 418)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 418 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.part data3_6 1357 2392)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 1357 2392 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_5 2883 866) (Block.part data3_6 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2883 866 (by decide +kernel)) (Block.ok.part holds3_6 0 1357 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_5 750 2133)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 750 2133 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_4 2365 1384) (Block.part data3_5 0 750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2365 1384 (by decide +kernel)) (Block.ok.part holds3_5 0 750 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_4 301 2064)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 301 2064 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_3 2120 1628) (Block.part data3_4 0 301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2120 1628 (by decide +kernel)) (Block.ok.part holds3_4 0 301 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_3 157 1963)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 157 1963 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 1948 1801) (Block.part data3_3 0 157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1948 1801 (by decide +kernel)) (Block.ok.part holds3_3 0 157 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 44 1904)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 44 1904 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 1925 1824) (Block.part data3_2 0 44))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1925 1824 (by decide +kernel)) (Block.ok.part holds3_2 0 44 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 57 1868)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 57 1868 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 1865 1883) (Block.part data3_1 0 57))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 1865 1883 (by decide +kernel)) (Block.ok.part holds3_1 0 57 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1865)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1865 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_11 3470 270) data2_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 3470 270 (by decide +kernel)) holds2_12)

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_10 3311 429) (Block.part data2_11 0 3470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 3311 429 (by decide +kernel)) (Block.ok.part holds2_11 0 3470 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 3219 521) (Block.part data2_10 0 3311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 3219 521 (by decide +kernel)) (Block.ok.part holds2_10 0 3311 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 3069 671) (Block.part data2_9 0 3219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3069 671 (by decide +kernel)) (Block.ok.part holds2_9 0 3219 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 2956 784) (Block.part data2_8 0 3069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2956 784 (by decide +kernel)) (Block.ok.part holds2_8 0 3069 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 3038 703) (Block.part data2_7 0 2956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3038 703 (by decide +kernel)) (Block.ok.part holds2_7 0 2956 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 3175 565) (Block.part data2_6 0 3038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3175 565 (by decide +kernel)) (Block.ok.part holds2_6 0 3038 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 3209 531) (Block.part data2_5 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3209 531 (by decide +kernel)) (Block.ok.part holds2_5 0 3175 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 3349 391) (Block.part data2_4 0 3209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3349 391 (by decide +kernel)) (Block.ok.part holds2_4 0 3209 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3496 244) (Block.part data2_3 0 3349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3496 244 (by decide +kernel)) (Block.ok.part holds2_3 0 3349 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3618 122) (Block.part data2_2 0 3496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3618 122 (by decide +kernel)) (Block.ok.part holds2_2 0 3496 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3689 51) (Block.part data2_1 0 3618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3689 51 (by decide +kernel)) (Block.ok.part holds2_1 0 3618 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3689)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3689 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_11 2966 842) data1_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 2966 842 (by decide +kernel)) holds1_12)

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_10 2334 1474) (Block.part data1_11 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 2334 1474 (by decide +kernel)) (Block.ok.part holds1_11 0 2966 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 1653 2156) (Block.part data1_10 0 2334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1653 2156 (by decide +kernel)) (Block.ok.part holds1_10 0 2334 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 936 2872) (Block.part data1_9 0 1653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 936 2872 (by decide +kernel)) (Block.ok.part holds1_9 0 1653 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_7 284 3524) (Block.part data1_8 0 936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 284 3524 (by decide +kernel)) (Block.ok.part holds1_8 0 936 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 3388 420) (Block.add data1_6 (Block.part data1_7 0 284)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3388 420 (by decide +kernel)) (Block.ok.add holds1_6 (Block.ok.part holds1_7 0 284 (by decide +kernel))))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 2678 1130) (Block.part data1_5 0 3388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2678 1130 (by decide +kernel)) (Block.ok.part holds1_5 0 3388 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 2026 1783) (Block.part data1_4 0 2678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2026 1783 (by decide +kernel)) (Block.ok.part holds1_4 0 2678 (by decide +kernel)))
