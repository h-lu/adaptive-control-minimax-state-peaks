module

public import PeakReview.Proofs.Edge20S016.Part00006

/-! Terminal root 20. The kernel checks every transition on 167,595 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S001.data0_10 1137 2782) (Block.part Edge20S016S002.data0_0 0 939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S001.holds0_10 1137 2782 (by decide +kernel)) (Block.ok.part Edge20S016S002.holds0_0 0 939 (by decide +kernel)))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S001.data0_9 1364 2555) (Block.part Edge20S016S001.data0_10 0 1137))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S001.holds0_9 1364 2555 (by decide +kernel)) (Block.ok.part Edge20S016S001.holds0_10 0 1137 (by decide +kernel)))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S001.data0_8 1538 2381) (Block.part Edge20S016S001.data0_9 0 1364))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S001.holds0_8 1538 2381 (by decide +kernel)) (Block.ok.part Edge20S016S001.holds0_9 0 1364 (by decide +kernel)))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S001.data0_7 1796 2123) (Block.part Edge20S016S001.data0_8 0 1538))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S001.holds0_7 1796 2123 (by decide +kernel)) (Block.ok.part Edge20S016S001.holds0_8 0 1538 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S001.data0_6 2112 1807) (Block.part Edge20S016S001.data0_7 0 1796))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S001.holds0_6 2112 1807 (by decide +kernel)) (Block.ok.part Edge20S016S001.holds0_7 0 1796 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S001.data0_5 2426 1493) (Block.part Edge20S016S001.data0_6 0 2112))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S001.holds0_5 2426 1493 (by decide +kernel)) (Block.ok.part Edge20S016S001.holds0_6 0 2112 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S001.data0_4 2621 1298) (Block.part Edge20S016S001.data0_5 0 2426))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S001.holds0_4 2621 1298 (by decide +kernel)) (Block.ok.part Edge20S016S001.holds0_5 0 2426 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S001.data0_3 2785 1134) (Block.part Edge20S016S001.data0_4 0 2621))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S001.holds0_3 2785 1134 (by decide +kernel)) (Block.ok.part Edge20S016S001.holds0_4 0 2621 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S001.data0_2 2885 1034) (Block.part Edge20S016S001.data0_3 0 2785))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S001.holds0_2 2885 1034 (by decide +kernel)) (Block.ok.part Edge20S016S001.holds0_3 0 2785 (by decide +kernel)))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S001.data0_1 3139 780) (Block.part Edge20S016S001.data0_2 0 2885))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S001.holds0_1 3139 780 (by decide +kernel)) (Block.ok.part Edge20S016S001.holds0_2 0 2885 (by decide +kernel)))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S001.data0_0 3453 465) (Block.part Edge20S016S001.data0_1 0 3139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S001.holds0_0 3453 465 (by decide +kernel)) (Block.ok.part Edge20S016S001.holds0_1 0 3139 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S000.data0_10 3798 121) (Block.part Edge20S016S001.data0_0 0 3453))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S000.holds0_10 3798 121 (by decide +kernel)) (Block.ok.part Edge20S016S001.holds0_0 0 3453 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.part Edge20S016S000.data0_10 104 3694)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S016S000.holds0_10 104 3694 (by decide +kernel))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S000.data0_9 467 3452) (Block.part Edge20S016S000.data0_10 0 104))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S000.holds0_9 467 3452 (by decide +kernel)) (Block.ok.part Edge20S016S000.holds0_10 0 104 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S000.data0_8 1042 2877) (Block.part Edge20S016S000.data0_9 0 467))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S000.holds0_8 1042 2877 (by decide +kernel)) (Block.ok.part Edge20S016S000.holds0_9 0 467 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S000.data0_7 1407 2512) (Block.part Edge20S016S000.data0_8 0 1042))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S000.holds0_7 1407 2512 (by decide +kernel)) (Block.ok.part Edge20S016S000.holds0_8 0 1042 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S000.data0_6 1547 2372) (Block.part Edge20S016S000.data0_7 0 1407))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S000.holds0_6 1547 2372 (by decide +kernel)) (Block.ok.part Edge20S016S000.holds0_7 0 1407 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S000.data0_5 1750 2169) (Block.part Edge20S016S000.data0_6 0 1547))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S000.holds0_5 1750 2169 (by decide +kernel)) (Block.ok.part Edge20S016S000.holds0_6 0 1547 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S000.data0_4 2209 1710) (Block.part Edge20S016S000.data0_5 0 1750))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S000.holds0_4 2209 1710 (by decide +kernel)) (Block.ok.part Edge20S016S000.holds0_5 0 1750 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S000.data0_3 2460 1459) (Block.part Edge20S016S000.data0_4 0 2209))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S000.holds0_3 2460 1459 (by decide +kernel)) (Block.ok.part Edge20S016S000.holds0_4 0 2209 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S000.data0_2 2798 1121) (Block.part Edge20S016S000.data0_3 0 2460))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S000.holds0_2 2798 1121 (by decide +kernel)) (Block.ok.part Edge20S016S000.holds0_3 0 2460 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S000.data0_1 3038 881) (Block.part Edge20S016S000.data0_2 0 2798))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S000.holds0_1 3038 881 (by decide +kernel)) (Block.ok.part Edge20S016S000.holds0_2 0 2798 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S000.data0_0 3436 482) (Block.part Edge20S016S000.data0_1 0 3038))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S000.holds0_0 3436 482 (by decide +kernel)) (Block.ok.part Edge20S016S000.holds0_1 0 3038 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part Edge20S016S000.data0_0 0 3436)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S016S000.holds0_0 0 3436 (by decide +kernel))

theorem holds18_71 : Block.ok 20 data18_71 :=
  Block.pass (b := (Block.part data19_65 1163 2811)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_65 1163 2811 (by decide +kernel))

theorem holds18_70 : Block.ok 20 data18_70 :=
  Block.pass (b := (Block.add (Block.part data19_64 2369 1605) (Block.part data19_65 0 1163))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_64 2369 1605 (by decide +kernel)) (Block.ok.part holds19_65 0 1163 (by decide +kernel)))

theorem holds18_69 : Block.ok 20 data18_69 :=
  Block.pass (b := (Block.add (Block.part data19_63 3437 537) (Block.part data19_64 0 2369))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_63 3437 537 (by decide +kernel)) (Block.ok.part holds19_64 0 2369 (by decide +kernel)))

theorem holds18_68 : Block.ok 20 data18_68 :=
  Block.pass (b := (Block.part data19_63 485 2952)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_63 485 2952 (by decide +kernel))

theorem holds18_67 : Block.ok 20 data18_67 :=
  Block.pass (b := (Block.add (Block.part data19_62 1561 2413) (Block.part data19_63 0 485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_62 1561 2413 (by decide +kernel)) (Block.ok.part holds19_63 0 485 (by decide +kernel)))

theorem holds18_66 : Block.ok 20 data18_66 :=
  Block.pass (b := (Block.add (Block.part data19_61 2579 1395) (Block.part data19_62 0 1561))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_61 2579 1395 (by decide +kernel)) (Block.ok.part holds19_62 0 1561 (by decide +kernel)))

theorem holds18_65 : Block.ok 20 data18_65 :=
  Block.pass (b := (Block.add (Block.part data19_60 3552 422) (Block.part data19_61 0 2579))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 3552 422 (by decide +kernel)) (Block.ok.part holds19_61 0 2579 (by decide +kernel)))

theorem holds18_64 : Block.ok 20 data18_64 :=
  Block.pass (b := (Block.part data19_60 474 3078)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_60 474 3078 (by decide +kernel))

theorem holds18_63 : Block.ok 20 data18_63 :=
  Block.pass (b := (Block.add (Block.part data19_59 1359 2615) (Block.part data19_60 0 474))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 1359 2615 (by decide +kernel)) (Block.ok.part holds19_60 0 474 (by decide +kernel)))

theorem holds18_62 : Block.ok 20 data18_62 :=
  Block.pass (b := (Block.add (Block.part data19_58 2221 1753) (Block.part data19_59 0 1359))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 2221 1753 (by decide +kernel)) (Block.ok.part holds19_59 0 1359 (by decide +kernel)))

theorem holds18_61 : Block.ok 20 data18_61 :=
  Block.pass (b := (Block.add (Block.part data19_57 3118 856) (Block.part data19_58 0 2221))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 3118 856 (by decide +kernel)) (Block.ok.part holds19_58 0 2221 (by decide +kernel)))

theorem holds18_60 : Block.ok 20 data18_60 :=
  Block.pass (b := (Block.add (Block.part data19_56 3969 5) (Block.part data19_57 0 3118))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 3969 5 (by decide +kernel)) (Block.ok.part holds19_57 0 3118 (by decide +kernel)))

theorem holds18_59 : Block.ok 20 data18_59 :=
  Block.pass (b := (Block.part data19_56 794 3175)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_56 794 3175 (by decide +kernel))

theorem holds18_58 : Block.ok 20 data18_58 :=
  Block.pass (b := (Block.add (Block.part data19_55 1333 2641) (Block.part data19_56 0 794))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 1333 2641 (by decide +kernel)) (Block.ok.part holds19_56 0 794 (by decide +kernel)))

theorem holds18_57 : Block.ok 20 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_54 1562 2412) (Block.part data19_55 0 1333))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 1562 2412 (by decide +kernel)) (Block.ok.part holds19_55 0 1333 (by decide +kernel)))

theorem holds18_56 : Block.ok 20 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_53 1663 2311) (Block.part data19_54 0 1562))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 1663 2311 (by decide +kernel)) (Block.ok.part holds19_54 0 1562 (by decide +kernel)))

theorem holds18_55 : Block.ok 20 data18_55 :=
  Block.pass (b := (Block.add (Block.part data19_52 1640 2334) (Block.part data19_53 0 1663))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 1640 2334 (by decide +kernel)) (Block.ok.part holds19_53 0 1663 (by decide +kernel)))

theorem holds18_54 : Block.ok 20 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_51 1793 2181) (Block.part data19_52 0 1640))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 1793 2181 (by decide +kernel)) (Block.ok.part holds19_52 0 1640 (by decide +kernel)))
