module

public import PeakReview.Proofs.Edge16S096S002.Part00006

/-! Terminal root 16. The kernel checks every transition on 163,647 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_10 2065 1861) (Block.part data4_11 0 1587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2065 1861 (by decide +kernel)) (Block.ok.part holds4_11 0 1587 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_9 2103 1823) (Block.part data4_10 0 2065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2103 1823 (by decide +kernel)) (Block.ok.part holds4_10 0 2065 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_8 2093 1833) (Block.part data4_9 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2093 1833 (by decide +kernel)) (Block.ok.part holds4_9 0 2103 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_7 1890 2036) (Block.part data4_8 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1890 2036 (by decide +kernel)) (Block.ok.part holds4_8 0 2093 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 1758 2169) (Block.part data4_7 0 1890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1758 2169 (by decide +kernel)) (Block.ok.part holds4_7 0 1890 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 1643 2283) (Block.part data4_6 0 1758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1643 2283 (by decide +kernel)) (Block.ok.part holds4_6 0 1758 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 1782 2144) (Block.part data4_5 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1782 2144 (by decide +kernel)) (Block.ok.part holds4_5 0 1643 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 1979 1947) (Block.part data4_4 0 1782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1979 1947 (by decide +kernel)) (Block.ok.part holds4_4 0 1782 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2282 1644) (Block.part data4_3 0 1979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2282 1644 (by decide +kernel)) (Block.ok.part holds4_3 0 1979 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2760 1166) (Block.part data4_2 0 2282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2760 1166 (by decide +kernel)) (Block.ok.part holds4_2 0 2282 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3370 556) (Block.part data4_1 0 2760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3370 556 (by decide +kernel)) (Block.ok.part holds4_1 0 2760 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3370)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3370 (by decide +kernel))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_13 3934 18) data3_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 3934 18 (by decide +kernel)) holds3_14)

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_12 3832 121) (Block.part data3_13 0 3934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 3832 121 (by decide +kernel)) (Block.ok.part holds3_13 0 3934 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_11 3873 79) (Block.part data3_12 0 3832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3873 79 (by decide +kernel)) (Block.ok.part holds3_12 0 3832 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_10 3915 37) (Block.part data3_11 0 3873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3915 37 (by decide +kernel)) (Block.ok.part holds3_11 0 3873 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_9 3712 241) (Block.part data3_10 0 3915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3712 241 (by decide +kernel)) (Block.ok.part holds3_10 0 3915 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 3527 425) (Block.part data3_9 0 3712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3527 425 (by decide +kernel)) (Block.ok.part holds3_9 0 3712 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 3123 830) (Block.part data3_8 0 3527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3123 830 (by decide +kernel)) (Block.ok.part holds3_8 0 3527 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 3011 941) (Block.part data3_7 0 3123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3011 941 (by decide +kernel)) (Block.ok.part holds3_7 0 3123 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 2964 988) (Block.part data3_6 0 3011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2964 988 (by decide +kernel)) (Block.ok.part holds3_6 0 3011 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 3004 949) (Block.part data3_5 0 2964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3004 949 (by decide +kernel)) (Block.ok.part holds3_5 0 2964 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 3068 884) (Block.part data3_4 0 3004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3068 884 (by decide +kernel)) (Block.ok.part holds3_4 0 3004 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 3162 791) (Block.part data3_3 0 3068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3162 791 (by decide +kernel)) (Block.ok.part holds3_3 0 3068 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3353 599) (Block.part data3_2 0 3162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3353 599 (by decide +kernel)) (Block.ok.part holds3_2 0 3162 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3689 263) (Block.part data3_1 0 3353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3689 263 (by decide +kernel)) (Block.ok.part holds3_1 0 3353 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3689)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3689 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_13 3113 716) data2_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3113 716 (by decide +kernel)) holds2_14)

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 2407 1421) (Block.part data2_13 0 3113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 2407 1421 (by decide +kernel)) (Block.ok.part holds2_13 0 3113 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 1786 2043) (Block.part data2_12 0 2407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 1786 2043 (by decide +kernel)) (Block.ok.part holds2_12 0 2407 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 1267 2561) (Block.part data2_11 0 1786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 1267 2561 (by decide +kernel)) (Block.ok.part holds2_11 0 1786 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_9 539 3290) (Block.part data2_10 0 1267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 539 3290 (by decide +kernel)) (Block.ok.part holds2_10 0 1267 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 3559 269) (Block.add data2_8 (Block.part data2_9 0 539)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3559 269 (by decide +kernel)) (Block.ok.add holds2_8 (Block.ok.part holds2_9 0 539 (by decide +kernel))))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 2861 968) (Block.part data2_7 0 3559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2861 968 (by decide +kernel)) (Block.ok.part holds2_7 0 3559 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 2310 1518) (Block.part data2_6 0 2861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2310 1518 (by decide +kernel)) (Block.ok.part holds2_6 0 2861 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1906 1923) (Block.part data2_5 0 2310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1906 1923 (by decide +kernel)) (Block.ok.part holds2_5 0 2310 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1502 2327) (Block.part data2_4 0 1906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1502 2327 (by decide +kernel)) (Block.ok.part holds2_4 0 1906 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 980 2848) (Block.part data2_3 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 980 2848 (by decide +kernel)) (Block.ok.part holds2_3 0 1502 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 484 3345) (Block.part data2_2 0 980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 484 3345 (by decide +kernel)) (Block.ok.part holds2_2 0 980 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 484 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_11 3041 865) data1_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3041 865 (by decide +kernel)) holds1_12)

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_10 2072 1835) (Block.part data1_11 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 2072 1835 (by decide +kernel)) (Block.ok.part holds1_11 0 3041 (by decide +kernel)))
