module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S102S002.Data

/-! Terminal root 16. The kernel checks every transition on 165,855 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1320 872)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1320 872 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 557 763)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 557 763 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 557)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 557 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 1033 1720)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1033 1720 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 2310 442) (Block.part data4_2 0 1033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2310 442 (by decide +kernel)) (Block.ok.part holds4_2 0 1033 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1147 1163)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1147 1163 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 2652 100) (Block.part data4_1 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2652 100 (by decide +kernel)) (Block.ok.part holds4_1 0 1147 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1325 1327)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1325 1327 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1325)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1325 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_5 1585 2367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 1585 2367 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_4 3234 718) (Block.part data3_5 0 1585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3234 718 (by decide +kernel)) (Block.ok.part holds3_5 0 1585 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_4 929 2305)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 929 2305 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_3 2871 1080) (Block.part data3_4 0 929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2871 1080 (by decide +kernel)) (Block.ok.part holds3_4 0 929 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_3 870 2001)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 870 2001 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 2640 1312) (Block.part data3_3 0 870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2640 1312 (by decide +kernel)) (Block.ok.part holds3_3 0 870 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 463 2177)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 463 2177 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 2331 1621) (Block.part data3_2 0 463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2331 1621 (by decide +kernel)) (Block.ok.part holds3_2 0 463 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 123 2208)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 123 2208 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2010 1941) (Block.part data3_1 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2010 1941 (by decide +kernel)) (Block.ok.part holds3_1 0 123 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2010)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2010 (by decide +kernel))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.part data2_10 646 3355)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 646 3355 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_9 1247 2753) (Block.part data2_10 0 646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 1247 2753 (by decide +kernel)) (Block.ok.part holds2_10 0 646 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_8 2215 1786) (Block.part data2_9 0 1247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 2215 1786 (by decide +kernel)) (Block.ok.part holds2_9 0 1247 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_7 2963 1037) (Block.part data2_8 0 2215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2963 1037 (by decide +kernel)) (Block.ok.part holds2_8 0 2215 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_6 3817 184) (Block.part data2_7 0 2963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3817 184 (by decide +kernel)) (Block.ok.part holds2_7 0 2963 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_6 753 3064)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_6 753 3064 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 1866 2134) (Block.part data2_6 0 753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1866 2134 (by decide +kernel)) (Block.ok.part holds2_6 0 753 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 2666 1335) (Block.part data2_5 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2666 1335 (by decide +kernel)) (Block.ok.part holds2_5 0 1866 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_3 3423 577) (Block.part data2_4 0 2666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3423 577 (by decide +kernel)) (Block.ok.part holds2_4 0 2666 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_3 79 3344)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 79 3344 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 1004 2997) (Block.part data2_3 0 79))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1004 2997 (by decide +kernel)) (Block.ok.part holds2_3 0 79 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 1932 2068) (Block.part data2_2 0 1004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1932 2068 (by decide +kernel)) (Block.ok.part holds2_2 0 1004 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2944 1056) (Block.part data2_1 0 1932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2944 1056 (by decide +kernel)) (Block.ok.part holds2_1 0 1932 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2944)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2944 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_12 3378 537) data1_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 3378 537 (by decide +kernel)) holds1_13)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 2830 1086) (Block.part data1_12 0 3378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 2830 1086 (by decide +kernel)) (Block.ok.part holds1_12 0 3378 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 2321 1594) (Block.part data1_11 0 2830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 2321 1594 (by decide +kernel)) (Block.ok.part holds1_11 0 2830 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 2009 1907) (Block.part data1_10 0 2321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2009 1907 (by decide +kernel)) (Block.ok.part holds1_10 0 2321 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 1658 2257) (Block.part data1_9 0 2009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1658 2257 (by decide +kernel)) (Block.ok.part holds1_9 0 2009 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 1240 2675) (Block.part data1_8 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1240 2675 (by decide +kernel)) (Block.ok.part holds1_8 0 1658 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 958 2958) (Block.part data1_7 0 1240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 958 2958 (by decide +kernel)) (Block.ok.part holds1_7 0 1240 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 714 3201) (Block.part data1_6 0 958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 714 3201 (by decide +kernel)) (Block.ok.part holds1_6 0 958 (by decide +kernel)))
