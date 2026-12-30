module

public import PeakReview.Proofs.Edge20S007.Part00048

/-! Terminal root 20. The kernel checks every transition on 165,398 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 372 3562) (Block.part data15_13 0 1512))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 372 3562 (by decide +kernel)) (Block.ok.part holds15_13 0 1512 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 3208 726) (Block.add data15_11 (Block.part data15_12 0 372)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 3208 726 (by decide +kernel)) (Block.ok.add holds15_11 (Block.ok.part holds15_12 0 372 (by decide +kernel))))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 2136 1798) (Block.part data15_10 0 3208))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2136 1798 (by decide +kernel)) (Block.ok.part holds15_10 0 3208 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 1112 2822) (Block.part data15_9 0 2136))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1112 2822 (by decide +kernel)) (Block.ok.part holds15_9 0 2136 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 148 3787) (Block.part data15_8 0 1112))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 148 3787 (by decide +kernel)) (Block.ok.part holds15_8 0 1112 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 3205 729) (Block.add data15_6 (Block.part data15_7 0 148)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 3205 729 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 148 (by decide +kernel))))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 2525 1409) (Block.part data15_5 0 3205))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 2525 1409 (by decide +kernel)) (Block.ok.part holds15_5 0 3205 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1773 2161) (Block.part data15_4 0 2525))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1773 2161 (by decide +kernel)) (Block.ok.part holds15_4 0 2525 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1104 2830) (Block.part data15_3 0 1773))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1104 2830 (by decide +kernel)) (Block.ok.part holds15_3 0 1773 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 534 3400) (Block.part data15_2 0 1104))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 534 3400 (by decide +kernel)) (Block.ok.part holds15_2 0 1104 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 534))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 534 (by decide +kernel)))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_16 3341 656) data14_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 3341 656 (by decide +kernel)) holds14_17)

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_15 2838 1159) (Block.part data14_16 0 3341))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 2838 1159 (by decide +kernel)) (Block.ok.part holds14_16 0 3341 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_14 2070 1927) (Block.part data14_15 0 2838))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 2070 1927 (by decide +kernel)) (Block.ok.part holds14_15 0 2838 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 1218 2778) (Block.part data14_14 0 2070))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1218 2778 (by decide +kernel)) (Block.ok.part holds14_14 0 2070 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 65 3932) (Block.part data14_13 0 1218))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 65 3932 (by decide +kernel)) (Block.ok.part holds14_13 0 1218 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 3093 904) (Block.add data14_11 (Block.part data14_12 0 65)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3093 904 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 65 (by decide +kernel))))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 2175 1821) (Block.part data14_10 0 3093))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2175 1821 (by decide +kernel)) (Block.ok.part holds14_10 0 3093 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 1246 2751) (Block.part data14_9 0 2175))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1246 2751 (by decide +kernel)) (Block.ok.part holds14_9 0 2175 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 346 3651) (Block.part data14_8 0 1246))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 346 3651 (by decide +kernel)) (Block.ok.part holds14_8 0 1246 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 3598 399) (Block.add data14_6 (Block.part data14_7 0 346)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 3598 399 (by decide +kernel)) (Block.ok.add holds14_6 (Block.ok.part holds14_7 0 346 (by decide +kernel))))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 2771 1225) (Block.part data14_5 0 3598))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 2771 1225 (by decide +kernel)) (Block.ok.part holds14_5 0 3598 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2107 1890) (Block.part data14_4 0 2771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2107 1890 (by decide +kernel)) (Block.ok.part holds14_4 0 2771 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1361 2636) (Block.part data14_3 0 2107))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1361 2636 (by decide +kernel)) (Block.ok.part holds14_3 0 2107 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 636 3361) (Block.part data14_2 0 1361))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 636 3361 (by decide +kernel)) (Block.ok.part holds14_2 0 1361 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 636))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 636 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_13 3879 68) data13_14)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 3879 68 (by decide +kernel)) holds13_14)

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_12 3587 359) (Block.part data13_13 0 3879))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 3587 359 (by decide +kernel)) (Block.ok.part holds13_13 0 3879 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_11 3234 713) (Block.part data13_12 0 3587))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 3234 713 (by decide +kernel)) (Block.ok.part holds13_12 0 3587 (by decide +kernel)))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 2747 1199) (Block.part data13_11 0 3234))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 2747 1199 (by decide +kernel)) (Block.ok.part holds13_11 0 3234 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 2153 1794) (Block.part data13_10 0 2747))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 2153 1794 (by decide +kernel)) (Block.ok.part holds13_10 0 2747 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 1460 2487) (Block.part data13_9 0 2153))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 1460 2487 (by decide +kernel)) (Block.ok.part holds13_9 0 2153 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 927 3019) (Block.part data13_8 0 1460))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 927 3019 (by decide +kernel)) (Block.ok.part holds13_8 0 1460 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 59 3888) (Block.part data13_7 0 927))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 59 3888 (by decide +kernel)) (Block.ok.part holds13_7 0 927 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 3170 777) (Block.add data13_5 (Block.part data13_6 0 59)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3170 777 (by decide +kernel)) (Block.ok.add holds13_5 (Block.ok.part holds13_6 0 59 (by decide +kernel))))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2266 1681) (Block.part data13_4 0 3170))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2266 1681 (by decide +kernel)) (Block.ok.part holds13_4 0 3170 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1496 2450) (Block.part data13_3 0 2266))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1496 2450 (by decide +kernel)) (Block.ok.part holds13_3 0 2266 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 800 3147) (Block.part data13_2 0 1496))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 800 3147 (by decide +kernel)) (Block.ok.part holds13_2 0 1496 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 800))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 800 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.part data12_12 362 3535)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_12 362 3535 (by decide +kernel))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_11 815 3082) (Block.part data12_12 0 362))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 815 3082 (by decide +kernel)) (Block.ok.part holds12_12 0 362 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 1318 2579) (Block.part data12_11 0 815))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 1318 2579 (by decide +kernel)) (Block.ok.part holds12_11 0 815 (by decide +kernel)))
