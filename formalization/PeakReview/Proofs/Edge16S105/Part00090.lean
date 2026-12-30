module

public import PeakReview.Proofs.Edge16S105.Part00083

/-! Terminal root 16. The kernel checks every transition on 158,880 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 1308 2720) (Block.part data13_6 0 1213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 1308 2720 (by decide +kernel)) (Block.ok.part holds13_6 0 1213 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 1350 2677) (Block.part data13_5 0 1308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 1350 2677 (by decide +kernel)) (Block.ok.part holds13_5 0 1308 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1251 2777) (Block.part data13_4 0 1350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1251 2777 (by decide +kernel)) (Block.ok.part holds13_4 0 1350 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 854 3173) (Block.part data13_3 0 1251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 854 3173 (by decide +kernel)) (Block.ok.part holds13_3 0 1251 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 383 3645) (Block.part data13_2 0 854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 383 3645 (by decide +kernel)) (Block.ok.part holds13_2 0 854 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 383 (by decide +kernel)))

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.part data12_11 441 3433)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_11 441 3433 (by decide +kernel))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 721 3152) (Block.part data12_11 0 441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 721 3152 (by decide +kernel)) (Block.ok.part holds12_11 0 441 (by decide +kernel)))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 1020 2853) (Block.part data12_10 0 721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 1020 2853 (by decide +kernel)) (Block.ok.part holds12_10 0 721 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 1191 2682) (Block.part data12_9 0 1020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1191 2682 (by decide +kernel)) (Block.ok.part holds12_9 0 1020 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 1262 2612) (Block.part data12_8 0 1191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1262 2612 (by decide +kernel)) (Block.ok.part holds12_8 0 1191 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1268 2605) (Block.part data12_7 0 1262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1268 2605 (by decide +kernel)) (Block.ok.part holds12_7 0 1262 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 1202 2671) (Block.part data12_6 0 1268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1202 2671 (by decide +kernel)) (Block.ok.part holds12_6 0 1268 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 954 2919) (Block.part data12_5 0 1202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 954 2919 (by decide +kernel)) (Block.ok.part holds12_5 0 1202 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 710 3164) (Block.part data12_4 0 954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 710 3164 (by decide +kernel)) (Block.ok.part holds12_4 0 954 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 388 3485) (Block.part data12_3 0 710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 388 3485 (by decide +kernel)) (Block.ok.part holds12_3 0 710 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 37 3836) (Block.part data12_2 0 388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 37 3836 (by decide +kernel)) (Block.ok.part holds12_2 0 388 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 37))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 37 (by decide +kernel)))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_10 3275 533) data11_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 3275 533 (by decide +kernel)) holds11_11)

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_9 2628 1181) (Block.part data11_10 0 3275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 2628 1181 (by decide +kernel)) (Block.ok.part holds11_10 0 3275 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_8 1810 1998) (Block.part data11_9 0 2628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 1810 1998 (by decide +kernel)) (Block.ok.part holds11_9 0 2628 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_7 1080 2729) (Block.part data11_8 0 1810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 1080 2729 (by decide +kernel)) (Block.ok.part holds11_8 0 1810 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_6 291 3517) (Block.part data11_7 0 1080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 291 3517 (by decide +kernel)) (Block.ok.part holds11_7 0 1080 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 3388 421) (Block.add data11_5 (Block.part data11_6 0 291)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3388 421 (by decide +kernel)) (Block.ok.add holds11_5 (Block.ok.part holds11_6 0 291 (by decide +kernel))))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 2565 1243) (Block.part data11_4 0 3388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2565 1243 (by decide +kernel)) (Block.ok.part holds11_4 0 3388 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 1786 2023) (Block.part data11_3 0 2565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1786 2023 (by decide +kernel)) (Block.ok.part holds11_3 0 2565 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 814 2994) (Block.part data11_2 0 1786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 814 2994 (by decide +kernel)) (Block.ok.part holds11_2 0 1786 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 814 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_8 2910 929) data10_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 2910 929 (by decide +kernel)) holds10_9)

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_7 1802 2037) (Block.part data10_8 0 2910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 1802 2037 (by decide +kernel)) (Block.ok.part holds10_8 0 2910 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_6 930 2909) (Block.part data10_7 0 1802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 930 2909 (by decide +kernel)) (Block.ok.part holds10_7 0 1802 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_5 95 3744) (Block.part data10_6 0 930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 95 3744 (by decide +kernel)) (Block.ok.part holds10_6 0 930 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 3100 739) (Block.add data10_4 (Block.part data10_5 0 95)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3100 739 (by decide +kernel)) (Block.ok.add holds10_4 (Block.ok.part holds10_5 0 95 (by decide +kernel))))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 2185 1654) (Block.part data10_3 0 3100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2185 1654 (by decide +kernel)) (Block.ok.part holds10_3 0 3100 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 1132 2707) (Block.part data10_2 0 2185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1132 2707 (by decide +kernel)) (Block.ok.part holds10_2 0 2185 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 1132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 1132 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_6 1563 2006) data9_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1563 2006 (by decide +kernel)) holds9_7)

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_4 3046 523) (Block.add data9_5 (Block.part data9_6 0 1563)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3046 523 (by decide +kernel)) (Block.ok.add holds9_5 (Block.ok.part holds9_6 0 1563 (by decide +kernel))))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_3 897 2672) (Block.part data9_4 0 3046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 897 2672 (by decide +kernel)) (Block.ok.part holds9_4 0 3046 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 2280 1289) (Block.add data9_2 (Block.part data9_3 0 897)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2280 1289 (by decide +kernel)) (Block.ok.add holds9_2 (Block.ok.part holds9_3 0 897 (by decide +kernel))))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 2280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 2280 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 3006 954) data8_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3006 954 (by decide +kernel)) holds8_4)
