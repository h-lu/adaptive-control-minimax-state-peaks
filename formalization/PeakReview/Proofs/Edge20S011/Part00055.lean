module

public import PeakReview.Proofs.Edge20S011.Part00048

/-! Terminal root 20. The kernel checks every transition on 165,303 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_15 2280 1668) (Block.part data15_16 0 3384))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 2280 1668 (by decide +kernel)) (Block.ok.part holds15_16 0 3384 (by decide +kernel)))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 1232 2716) (Block.part data15_15 0 2280))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 1232 2716 (by decide +kernel)) (Block.ok.part holds15_15 0 2280 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 295 3653) (Block.part data15_14 0 1232))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 295 3653 (by decide +kernel)) (Block.ok.part holds15_14 0 1232 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_11 3184 765) (Block.add data15_12 (Block.part data15_13 0 295)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3184 765 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 295 (by decide +kernel))))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 2337 1611) (Block.part data15_11 0 3184))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 2337 1611 (by decide +kernel)) (Block.ok.part holds15_11 0 3184 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 1584 2364) (Block.part data15_10 0 2337))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 1584 2364 (by decide +kernel)) (Block.ok.part holds15_10 0 2337 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 895 3053) (Block.part data15_9 0 1584))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 895 3053 (by decide +kernel)) (Block.ok.part holds15_9 0 1584 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 108 3840) (Block.part data15_8 0 895))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 108 3840 (by decide +kernel)) (Block.ok.part holds15_8 0 895 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 3313 635) (Block.add data15_6 (Block.part data15_7 0 108)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 3313 635 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 108 (by decide +kernel))))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 2599 1349) (Block.part data15_5 0 3313))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 2599 1349 (by decide +kernel)) (Block.ok.part holds15_5 0 3313 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1879 2069) (Block.part data15_4 0 2599))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1879 2069 (by decide +kernel)) (Block.ok.part holds15_4 0 2599 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1215 2733) (Block.part data15_3 0 1879))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1215 2733 (by decide +kernel)) (Block.ok.part holds15_3 0 1879 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 566 3382) (Block.part data15_2 0 1215))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 566 3382 (by decide +kernel)) (Block.ok.part holds15_2 0 1215 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 566))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 566 (by decide +kernel)))

theorem holds13_22 : Block.ok 20 data13_22 :=
  Block.pass (b := (Block.add (Block.part data14_27 2984 973) data14_28)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_27 2984 973 (by decide +kernel)) holds14_28)

theorem holds13_21 : Block.ok 20 data13_21 :=
  Block.pass (b := (Block.add (Block.part data14_26 2069 1888) (Block.part data14_27 0 2984))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_26 2069 1888 (by decide +kernel)) (Block.ok.part holds14_27 0 2984 (by decide +kernel)))

theorem holds13_20 : Block.ok 20 data13_20 :=
  Block.pass (b := (Block.add (Block.part data14_25 1103 2855) (Block.part data14_26 0 2069))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_25 1103 2855 (by decide +kernel)) (Block.ok.part holds14_26 0 2069 (by decide +kernel)))

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_23 3951 6) (Block.add data14_24 (Block.part data14_25 0 1103)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 3951 6 (by decide +kernel)) (Block.ok.add holds14_24 (Block.ok.part holds14_25 0 1103 (by decide +kernel))))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_22 3003 954) (Block.part data14_23 0 3951))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 3003 954 (by decide +kernel)) (Block.ok.part holds14_23 0 3951 (by decide +kernel)))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_21 1880 2078) (Block.part data14_22 0 3003))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 1880 2078 (by decide +kernel)) (Block.ok.part holds14_22 0 3003 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_20 809 3148) (Block.part data14_21 0 1880))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 809 3148 (by decide +kernel)) (Block.ok.part holds14_21 0 1880 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_18 3639 319) (Block.add data14_19 (Block.part data14_20 0 809)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 3639 319 (by decide +kernel)) (Block.ok.add holds14_19 (Block.ok.part holds14_20 0 809 (by decide +kernel))))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_17 2440 1517) (Block.part data14_18 0 3639))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 2440 1517 (by decide +kernel)) (Block.ok.part holds14_18 0 3639 (by decide +kernel)))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_16 1216 2741) (Block.part data14_17 0 2440))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 1216 2741 (by decide +kernel)) (Block.ok.part holds14_17 0 2440 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_14 3852 106) (Block.add data14_15 (Block.part data14_16 0 1216)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 3852 106 (by decide +kernel)) (Block.ok.add holds14_15 (Block.ok.part holds14_16 0 1216 (by decide +kernel))))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 2752 1205) (Block.part data14_14 0 3852))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 2752 1205 (by decide +kernel)) (Block.ok.part holds14_14 0 3852 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 1724 2233) (Block.part data14_13 0 2752))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 1724 2233 (by decide +kernel)) (Block.ok.part holds14_13 0 2752 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 814 3143) (Block.part data14_12 0 1724))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 814 3143 (by decide +kernel)) (Block.ok.part holds14_12 0 1724 (by decide +kernel)))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 3680 277) (Block.add data14_10 (Block.part data14_11 0 814)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 3680 277 (by decide +kernel)) (Block.ok.add holds14_10 (Block.ok.part holds14_11 0 814 (by decide +kernel))))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 2864 1093) (Block.part data14_9 0 3680))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 2864 1093 (by decide +kernel)) (Block.ok.part holds14_9 0 3680 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 1986 1972) (Block.part data14_8 0 2864))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 1986 1972 (by decide +kernel)) (Block.ok.part holds14_8 0 2864 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 951 3006) (Block.part data14_7 0 1986))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 951 3006 (by decide +kernel)) (Block.ok.part holds14_7 0 1986 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 9 3948) (Block.part data14_6 0 951))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 9 3948 (by decide +kernel)) (Block.ok.part holds14_6 0 951 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2903 1055) (Block.add data14_4 (Block.part data14_5 0 9)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2903 1055 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 9 (by decide +kernel))))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1971 1986) (Block.part data14_3 0 2903))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1971 1986 (by decide +kernel)) (Block.ok.part holds14_3 0 2903 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 962 2995) (Block.part data14_2 0 1971))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 962 2995 (by decide +kernel)) (Block.ok.part holds14_2 0 1971 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 962))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 962 (by decide +kernel)))

theorem holds12_17 : Block.ok 20 data12_17 :=
  Block.pass (b := (Block.add (Block.part data13_21 2961 953) data13_22)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_21 2961 953 (by decide +kernel)) holds13_22)

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_20 1912 2003) (Block.part data13_21 0 2961))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_20 1912 2003 (by decide +kernel)) (Block.ok.part holds13_21 0 2961 (by decide +kernel)))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_19 988 2926) (Block.part data13_20 0 1912))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_19 988 2926 (by decide +kernel)) (Block.ok.part holds13_20 0 1912 (by decide +kernel)))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_18 87 3828) (Block.part data13_19 0 988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_18 87 3828 (by decide +kernel)) (Block.ok.part holds13_19 0 988 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_16 3141 774) (Block.add data13_17 (Block.part data13_18 0 87)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 3141 774 (by decide +kernel)) (Block.ok.add holds13_17 (Block.ok.part holds13_18 0 87 (by decide +kernel))))
