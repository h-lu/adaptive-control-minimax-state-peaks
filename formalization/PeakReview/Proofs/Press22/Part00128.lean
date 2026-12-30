module

public import PeakReview.Proofs.Press22.Part00122

/-! Terminal root 22. The kernel checks every transition on 146,627 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_6 : Block.ok 22 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_7 889 3173) (Block.part data27_8 0 2022))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 889 3173 (by decide +kernel)) (Block.ok.part holds27_8 0 2022 (by decide +kernel)))

theorem holds26_5 : Block.ok 22 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_5 3903 159) (Block.add data27_6 (Block.part data27_7 0 889)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 3903 159 (by decide +kernel)) (Block.ok.add holds27_6 (Block.ok.part holds27_7 0 889 (by decide +kernel))))

theorem holds26_4 : Block.ok 22 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_4 3061 1002) (Block.part data27_5 0 3903))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 3061 1002 (by decide +kernel)) (Block.ok.part holds27_5 0 3903 (by decide +kernel)))

theorem holds26_3 : Block.ok 22 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_3 2142 1920) (Block.part data27_4 0 3061))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 2142 1920 (by decide +kernel)) (Block.ok.part holds27_4 0 3061 (by decide +kernel)))

theorem holds26_2 : Block.ok 22 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_2 1408 2654) (Block.part data27_3 0 2142))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 1408 2654 (by decide +kernel)) (Block.ok.part holds27_3 0 2142 (by decide +kernel)))

theorem holds26_1 : Block.ok 22 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_1 609 3453) (Block.part data27_2 0 1408))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 609 3453 (by decide +kernel)) (Block.ok.part holds27_2 0 1408 (by decide +kernel)))

theorem holds26_0 : Block.ok 22 data26_0 :=
  Block.pass (b := (Block.add data27_0 (Block.part data27_1 0 609))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds27_0 (Block.ok.part holds27_1 0 609 (by decide +kernel)))

theorem holds25_33 : Block.ok 22 data25_33 :=
  Block.pass (b := (Block.add (Block.part data26_44 2633 1396) data26_45)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_44 2633 1396 (by decide +kernel)) holds26_45)

theorem holds25_32 : Block.ok 22 data25_32 :=
  Block.pass (b := (Block.add (Block.part data26_43 1127 2902) (Block.part data26_44 0 2633))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_43 1127 2902 (by decide +kernel)) (Block.ok.part holds26_44 0 2633 (by decide +kernel)))

theorem holds25_31 : Block.ok 22 data25_31 :=
  Block.pass (b := (Block.add (Block.part data26_41 3725 304) (Block.add data26_42 (Block.part data26_43 0 1127)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_41 3725 304 (by decide +kernel)) (Block.ok.add holds26_42 (Block.ok.part holds26_43 0 1127 (by decide +kernel))))

theorem holds25_30 : Block.ok 22 data25_30 :=
  Block.pass (b := (Block.add (Block.part data26_40 2176 1853) (Block.part data26_41 0 3725))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_40 2176 1853 (by decide +kernel)) (Block.ok.part holds26_41 0 3725 (by decide +kernel)))

theorem holds25_29 : Block.ok 22 data25_29 :=
  Block.pass (b := (Block.add (Block.part data26_39 792 3237) (Block.part data26_40 0 2176))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_39 792 3237 (by decide +kernel)) (Block.ok.part holds26_40 0 2176 (by decide +kernel)))

theorem holds25_28 : Block.ok 22 data25_28 :=
  Block.pass (b := (Block.add (Block.part data26_37 3472 557) (Block.add data26_38 (Block.part data26_39 0 792)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_37 3472 557 (by decide +kernel)) (Block.ok.add holds26_38 (Block.ok.part holds26_39 0 792 (by decide +kernel))))

theorem holds25_27 : Block.ok 22 data25_27 :=
  Block.pass (b := (Block.add (Block.part data26_36 2134 1895) (Block.part data26_37 0 3472))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_36 2134 1895 (by decide +kernel)) (Block.ok.part holds26_37 0 3472 (by decide +kernel)))

theorem holds25_26 : Block.ok 22 data25_26 :=
  Block.pass (b := (Block.add (Block.part data26_35 747 3282) (Block.part data26_36 0 2134))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_35 747 3282 (by decide +kernel)) (Block.ok.part holds26_36 0 2134 (by decide +kernel)))

theorem holds25_25 : Block.ok 22 data25_25 :=
  Block.pass (b := (Block.add (Block.part data26_33 3390 639) (Block.add data26_34 (Block.part data26_35 0 747)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_33 3390 639 (by decide +kernel)) (Block.ok.add holds26_34 (Block.ok.part holds26_35 0 747 (by decide +kernel))))

theorem holds25_24 : Block.ok 22 data25_24 :=
  Block.pass (b := (Block.add (Block.part data26_32 2002 2027) (Block.part data26_33 0 3390))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_32 2002 2027 (by decide +kernel)) (Block.ok.part holds26_33 0 3390 (by decide +kernel)))

theorem holds25_23 : Block.ok 22 data25_23 :=
  Block.pass (b := (Block.add (Block.part data26_31 637 3392) (Block.part data26_32 0 2002))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_31 637 3392 (by decide +kernel)) (Block.ok.part holds26_32 0 2002 (by decide +kernel)))

theorem holds25_22 : Block.ok 22 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_29 3386 643) (Block.add data26_30 (Block.part data26_31 0 637)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_29 3386 643 (by decide +kernel)) (Block.ok.add holds26_30 (Block.ok.part holds26_31 0 637 (by decide +kernel))))

theorem holds25_21 : Block.ok 22 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_28 1855 2174) (Block.part data26_29 0 3386))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_28 1855 2174 (by decide +kernel)) (Block.ok.part holds26_29 0 3386 (by decide +kernel)))

theorem holds25_20 : Block.ok 22 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_27 259 3770) (Block.part data26_28 0 1855))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_27 259 3770 (by decide +kernel)) (Block.ok.part holds26_28 0 1855 (by decide +kernel)))

theorem holds25_19 : Block.ok 22 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_25 2794 1235) (Block.add data26_26 (Block.part data26_27 0 259)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_25 2794 1235 (by decide +kernel)) (Block.ok.add holds26_26 (Block.ok.part holds26_27 0 259 (by decide +kernel))))

theorem holds25_18 : Block.ok 22 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_24 1313 2716) (Block.part data26_25 0 2794))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_24 1313 2716 (by decide +kernel)) (Block.ok.part holds26_25 0 2794 (by decide +kernel)))

theorem holds25_17 : Block.ok 22 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_22 3826 203) (Block.add data26_23 (Block.part data26_24 0 1313)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_22 3826 203 (by decide +kernel)) (Block.ok.add holds26_23 (Block.ok.part holds26_24 0 1313 (by decide +kernel))))

theorem holds25_16 : Block.ok 22 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_21 2247 1782) (Block.part data26_22 0 3826))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_21 2247 1782 (by decide +kernel)) (Block.ok.part holds26_22 0 3826 (by decide +kernel)))

theorem holds25_15 : Block.ok 22 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_20 567 3462) (Block.part data26_21 0 2247))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 567 3462 (by decide +kernel)) (Block.ok.part holds26_21 0 2247 (by decide +kernel)))

theorem holds25_14 : Block.ok 22 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_18 2990 1039) (Block.add data26_19 (Block.part data26_20 0 567)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 2990 1039 (by decide +kernel)) (Block.ok.add holds26_19 (Block.ok.part holds26_20 0 567 (by decide +kernel))))

theorem holds25_13 : Block.ok 22 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_17 1563 2466) (Block.part data26_18 0 2990))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 1563 2466 (by decide +kernel)) (Block.ok.part holds26_18 0 2990 (by decide +kernel)))

theorem holds25_12 : Block.ok 22 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_16 150 3879) (Block.part data26_17 0 1563))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 150 3879 (by decide +kernel)) (Block.ok.part holds26_17 0 1563 (by decide +kernel)))

theorem holds25_11 : Block.ok 22 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_14 2730 1299) (Block.add data26_15 (Block.part data26_16 0 150)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 2730 1299 (by decide +kernel)) (Block.ok.add holds26_15 (Block.ok.part holds26_16 0 150 (by decide +kernel))))

theorem holds25_10 : Block.ok 22 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_13 1359 2670) (Block.part data26_14 0 2730))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 1359 2670 (by decide +kernel)) (Block.ok.part holds26_14 0 2730 (by decide +kernel)))

theorem holds25_9 : Block.ok 22 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_11 3809 220) (Block.add data26_12 (Block.part data26_13 0 1359)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 3809 220 (by decide +kernel)) (Block.ok.add holds26_12 (Block.ok.part holds26_13 0 1359 (by decide +kernel))))

theorem holds25_8 : Block.ok 22 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_10 2172 1857) (Block.part data26_11 0 3809))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 2172 1857 (by decide +kernel)) (Block.ok.part holds26_11 0 3809 (by decide +kernel)))

theorem holds25_7 : Block.ok 22 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_9 779 3250) (Block.part data26_10 0 2172))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 779 3250 (by decide +kernel)) (Block.ok.part holds26_10 0 2172 (by decide +kernel)))

theorem holds25_6 : Block.ok 22 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_7 3503 526) (Block.add data26_8 (Block.part data26_9 0 779)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 3503 526 (by decide +kernel)) (Block.ok.add holds26_8 (Block.ok.part holds26_9 0 779 (by decide +kernel))))

theorem holds25_5 : Block.ok 22 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_6 2188 1841) (Block.part data26_7 0 3503))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 2188 1841 (by decide +kernel)) (Block.ok.part holds26_7 0 3503 (by decide +kernel)))
