module

public import PeakReview.Proofs.Edge20S017.Part00083

/-! Terminal root 20. The kernel checks every transition on 164,243 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_15 3139 697) (Block.part data10_16 0 3494))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 3139 697 (by decide +kernel)) (Block.ok.part holds10_16 0 3494 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_14 2631 1206) (Block.part data10_15 0 3139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 2631 1206 (by decide +kernel)) (Block.ok.part holds10_15 0 3139 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_13 2174 1663) (Block.part data10_14 0 2631))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 2174 1663 (by decide +kernel)) (Block.ok.part holds10_14 0 2631 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_12 1859 1977) (Block.part data10_13 0 2174))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 1859 1977 (by decide +kernel)) (Block.ok.part holds10_13 0 2174 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_11 1355 2482) (Block.part data10_12 0 1859))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 1355 2482 (by decide +kernel)) (Block.ok.part holds10_12 0 1859 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_10 714 3122) (Block.part data10_11 0 1355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 714 3122 (by decide +kernel)) (Block.ok.part holds10_11 0 1355 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_9 268 3569) (Block.part data10_10 0 714))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 268 3569 (by decide +kernel)) (Block.ok.part holds10_10 0 714 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_7 3733 103) (Block.add data10_8 (Block.part data10_9 0 268)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3733 103 (by decide +kernel)) (Block.ok.add holds10_8 (Block.ok.part holds10_9 0 268 (by decide +kernel))))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 3460 377) (Block.part data10_7 0 3733))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3460 377 (by decide +kernel)) (Block.ok.part holds10_7 0 3733 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 3026 810) (Block.part data10_6 0 3460))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3026 810 (by decide +kernel)) (Block.ok.part holds10_6 0 3460 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 2494 1343) (Block.part data10_5 0 3026))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2494 1343 (by decide +kernel)) (Block.ok.part holds10_5 0 3026 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 1769 2068) (Block.part data10_4 0 2494))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 1769 2068 (by decide +kernel)) (Block.ok.part holds10_4 0 2494 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 1250 2586) (Block.part data10_3 0 1769))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1250 2586 (by decide +kernel)) (Block.ok.part holds10_3 0 1769 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 646 3191) (Block.part data10_2 0 1250))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 646 3191 (by decide +kernel)) (Block.ok.part holds10_2 0 1250 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 646))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 646 (by decide +kernel)))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_14 2613 1270) data9_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2613 1270 (by decide +kernel)) holds9_15)

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_13 1339 2544) (Block.part data9_14 0 2613))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1339 2544 (by decide +kernel)) (Block.ok.part holds9_14 0 2613 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_12 8 3875) (Block.part data9_13 0 1339))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 8 3875 (by decide +kernel)) (Block.ok.part holds9_13 0 1339 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_10 2653 1231) (Block.add data9_11 (Block.part data9_12 0 8)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 2653 1231 (by decide +kernel)) (Block.ok.add holds9_11 (Block.ok.part holds9_12 0 8 (by decide +kernel))))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_9 1531 2352) (Block.part data9_10 0 2653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 1531 2352 (by decide +kernel)) (Block.ok.part holds9_10 0 2653 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_8 304 3579) (Block.part data9_9 0 1531))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 304 3579 (by decide +kernel)) (Block.ok.part holds9_9 0 1531 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_6 2956 927) (Block.add data9_7 (Block.part data9_8 0 304)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2956 927 (by decide +kernel)) (Block.ok.add holds9_7 (Block.ok.part holds9_8 0 304 (by decide +kernel))))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_5 1688 2196) (Block.part data9_6 0 2956))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1688 2196 (by decide +kernel)) (Block.ok.part holds9_6 0 2956 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_4 367 3516) (Block.part data9_5 0 1688))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 367 3516 (by decide +kernel)) (Block.ok.part holds9_5 0 1688 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 2770 1113) (Block.add data9_3 (Block.part data9_4 0 367)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2770 1113 (by decide +kernel)) (Block.ok.add holds9_3 (Block.ok.part holds9_4 0 367 (by decide +kernel))))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 1422 2461) (Block.part data9_2 0 2770))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1422 2461 (by decide +kernel)) (Block.ok.part holds9_2 0 2770 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 1422))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 1422 (by decide +kernel)))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_10 2756 1274) data8_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2756 1274 (by decide +kernel)) holds8_11)

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_9 1345 2685) (Block.part data8_10 0 2756))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1345 2685 (by decide +kernel)) (Block.ok.part holds8_10 0 2756 (by decide +kernel)))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_8 30 4000) (Block.part data8_9 0 1345))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 30 4000 (by decide +kernel)) (Block.ok.part holds8_9 0 1345 (by decide +kernel)))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_6 2840 1190) (Block.add data8_7 (Block.part data8_8 0 30)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2840 1190 (by decide +kernel)) (Block.ok.add holds8_7 (Block.ok.part holds8_8 0 30 (by decide +kernel))))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_5 1615 2415) (Block.part data8_6 0 2840))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1615 2415 (by decide +kernel)) (Block.ok.part holds8_6 0 2840 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_4 221 3809) (Block.part data8_5 0 1615))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 221 3809 (by decide +kernel)) (Block.ok.part holds8_5 0 1615 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2881 1149) (Block.add data8_3 (Block.part data8_4 0 221)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2881 1149 (by decide +kernel)) (Block.ok.add holds8_3 (Block.ok.part holds8_4 0 221 (by decide +kernel))))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1503 2527) (Block.part data8_2 0 2881))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1503 2527 (by decide +kernel)) (Block.ok.part holds8_2 0 2881 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1503))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1503 (by decide +kernel)))

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_7 1940 1886) data7_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1940 1886 (by decide +kernel)) holds7_8)

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_6 18 3808) (Block.part data7_7 0 1940))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 18 3808 (by decide +kernel)) (Block.ok.part holds7_7 0 1940 (by decide +kernel)))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_4 1961 1866) (Block.add data7_5 (Block.part data7_6 0 18)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1961 1866 (by decide +kernel)) (Block.ok.add holds7_5 (Block.ok.part holds7_6 0 18 (by decide +kernel))))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_3 114 3712) (Block.part data7_4 0 1961))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 114 3712 (by decide +kernel)) (Block.ok.part holds7_4 0 1961 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1994 1832) (Block.add data7_2 (Block.part data7_3 0 114)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1994 1832 (by decide +kernel)) (Block.ok.add holds7_2 (Block.ok.part holds7_3 0 114 (by decide +kernel))))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1994))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1994 (by decide +kernel)))
