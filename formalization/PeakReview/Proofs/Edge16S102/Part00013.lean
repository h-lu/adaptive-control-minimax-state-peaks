module

public import PeakReview.Proofs.Edge16S102.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,822 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S002.data0_9 341 3607) (Block.part Edge16S102S002.data0_10 0 1129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S002.holds0_9 341 3607 (by decide +kernel)) (Block.ok.part Edge16S102S002.holds0_10 0 1129 (by decide +kernel)))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S002.data0_7 3438 510) (Block.add Edge16S102S002.data0_8 (Block.part Edge16S102S002.data0_9 0 341)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S002.holds0_7 3438 510 (by decide +kernel)) (Block.ok.add Edge16S102S002.holds0_8 (Block.ok.part Edge16S102S002.holds0_9 0 341 (by decide +kernel))))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S002.data0_6 2538 1411) (Block.part Edge16S102S002.data0_7 0 3438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S002.holds0_6 2538 1411 (by decide +kernel)) (Block.ok.part Edge16S102S002.holds0_7 0 3438 (by decide +kernel)))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S002.data0_5 1658 2290) (Block.part Edge16S102S002.data0_6 0 2538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S002.holds0_5 1658 2290 (by decide +kernel)) (Block.ok.part Edge16S102S002.holds0_6 0 2538 (by decide +kernel)))

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S002.data0_4 925 3023) (Block.part Edge16S102S002.data0_5 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S002.holds0_4 925 3023 (by decide +kernel)) (Block.ok.part Edge16S102S002.holds0_5 0 1658 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S002.data0_3 148 3800) (Block.part Edge16S102S002.data0_4 0 925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S002.holds0_3 148 3800 (by decide +kernel)) (Block.ok.part Edge16S102S002.holds0_4 0 925 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S002.data0_1 3386 562) (Block.add Edge16S102S002.data0_2 (Block.part Edge16S102S002.data0_3 0 148)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S002.holds0_1 3386 562 (by decide +kernel)) (Block.ok.add Edge16S102S002.holds0_2 (Block.ok.part Edge16S102S002.holds0_3 0 148 (by decide +kernel))))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S002.data0_0 2739 1209) (Block.part Edge16S102S002.data0_1 0 3386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S002.holds0_0 2739 1209 (by decide +kernel)) (Block.ok.part Edge16S102S002.holds0_1 0 3386 (by decide +kernel)))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_12 2007 1942) (Block.part Edge16S102S002.data0_0 0 2739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_12 2007 1942 (by decide +kernel)) (Block.ok.part Edge16S102S002.holds0_0 0 2739 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_11 1510 2438) (Block.part Edge16S102S001.data0_12 0 2007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_11 1510 2438 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_12 0 2007 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_10 1094 2854) (Block.part Edge16S102S001.data0_11 0 1510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_10 1094 2854 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_11 0 1510 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_9 806 3142) (Block.part Edge16S102S001.data0_10 0 1094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_9 806 3142 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_10 0 1094 (by decide +kernel)))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_8 428 3520) (Block.part Edge16S102S001.data0_9 0 806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_8 428 3520 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_9 0 806 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_7 266 3682) (Block.part Edge16S102S001.data0_8 0 428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_7 266 3682 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_8 0 428 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_6 152 3797) (Block.part Edge16S102S001.data0_7 0 266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_6 152 3797 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_7 0 266 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_5 158 3790) (Block.part Edge16S102S001.data0_6 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_5 158 3790 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_6 0 152 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_4 299 3649) (Block.part Edge16S102S001.data0_5 0 158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_4 299 3649 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_5 0 158 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_3 878 3070) (Block.part Edge16S102S001.data0_4 0 299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_3 878 3070 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_4 0 299 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_2 1377 2571) (Block.part Edge16S102S001.data0_3 0 878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_2 1377 2571 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_3 0 878 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_1 1723 2225) (Block.part Edge16S102S001.data0_2 0 1377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_1 1723 2225 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_2 0 1377 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S001.data0_0 2216 1732) (Block.part Edge16S102S001.data0_1 0 1723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S001.holds0_0 2216 1732 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_1 0 1723 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S000.data0_12 3090 859) (Block.part Edge16S102S001.data0_0 0 2216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S000.holds0_12 3090 859 (by decide +kernel)) (Block.ok.part Edge16S102S001.holds0_0 0 2216 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.part Edge16S102S000.data0_12 52 3038)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S102S000.holds0_12 52 3038 (by decide +kernel))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S000.data0_11 857 3091) (Block.part Edge16S102S000.data0_12 0 52))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S000.holds0_11 857 3091 (by decide +kernel)) (Block.ok.part Edge16S102S000.holds0_12 0 52 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S000.data0_10 1601 2347) (Block.part Edge16S102S000.data0_11 0 857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S000.holds0_10 1601 2347 (by decide +kernel)) (Block.ok.part Edge16S102S000.holds0_11 0 857 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S000.data0_9 2376 1572) (Block.part Edge16S102S000.data0_10 0 1601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S000.holds0_9 2376 1572 (by decide +kernel)) (Block.ok.part Edge16S102S000.holds0_10 0 1601 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S000.data0_8 3113 835) (Block.part Edge16S102S000.data0_9 0 2376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S000.holds0_8 3113 835 (by decide +kernel)) (Block.ok.part Edge16S102S000.holds0_9 0 2376 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S000.data0_7 3788 160) (Block.part Edge16S102S000.data0_8 0 3113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S000.holds0_7 3788 160 (by decide +kernel)) (Block.ok.part Edge16S102S000.holds0_8 0 3113 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.part Edge16S102S000.data0_7 451 3337)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S102S000.holds0_7 451 3337 (by decide +kernel))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S000.data0_6 774 3175) (Block.part Edge16S102S000.data0_7 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S000.holds0_6 774 3175 (by decide +kernel)) (Block.ok.part Edge16S102S000.holds0_7 0 451 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S000.data0_5 800 3148) (Block.part Edge16S102S000.data0_6 0 774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S000.holds0_5 800 3148 (by decide +kernel)) (Block.ok.part Edge16S102S000.holds0_6 0 774 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S000.data0_4 868 3080) (Block.part Edge16S102S000.data0_5 0 800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S000.holds0_4 868 3080 (by decide +kernel)) (Block.ok.part Edge16S102S000.holds0_5 0 800 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S000.data0_3 736 3212) (Block.part Edge16S102S000.data0_4 0 868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S000.holds0_3 736 3212 (by decide +kernel)) (Block.ok.part Edge16S102S000.holds0_4 0 868 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S000.data0_2 362 3586) (Block.part Edge16S102S000.data0_3 0 736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S000.holds0_2 362 3586 (by decide +kernel)) (Block.ok.part Edge16S102S000.holds0_3 0 736 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S000.data0_1 88 3860) (Block.part Edge16S102S000.data0_2 0 362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S000.holds0_1 88 3860 (by decide +kernel)) (Block.ok.part Edge16S102S000.holds0_2 0 362 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.add Edge16S102S000.data0_0 (Block.part Edge16S102S000.data0_1 0 88))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add Edge16S102S000.holds0_0 (Block.ok.part Edge16S102S000.holds0_1 0 88 (by decide +kernel)))

theorem holds24_61 : Block.ok 16 data24_61 :=
  Block.pass (b := (Block.add (Block.part data25_76 2121 1899) data25_77)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_76 2121 1899 (by decide +kernel)) holds25_77)

theorem holds24_60 : Block.ok 16 data24_60 :=
  Block.pass (b := (Block.add (Block.part data25_75 311 3709) (Block.part data25_76 0 2121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_75 311 3709 (by decide +kernel)) (Block.ok.part holds25_76 0 2121 (by decide +kernel)))

theorem holds24_59 : Block.ok 16 data24_59 :=
  Block.pass (b := (Block.add (Block.part data25_73 2445 1576) (Block.add data25_74 (Block.part data25_75 0 311)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_73 2445 1576 (by decide +kernel)) (Block.ok.add holds25_74 (Block.ok.part holds25_75 0 311 (by decide +kernel))))

theorem holds24_58 : Block.ok 16 data24_58 :=
  Block.pass (b := (Block.add (Block.part data25_72 615 3405) (Block.part data25_73 0 2445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_72 615 3405 (by decide +kernel)) (Block.ok.part holds25_73 0 2445 (by decide +kernel)))

theorem holds24_57 : Block.ok 16 data24_57 :=
  Block.pass (b := (Block.add (Block.part data25_70 2951 1069) (Block.add data25_71 (Block.part data25_72 0 615)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_70 2951 1069 (by decide +kernel)) (Block.ok.add holds25_71 (Block.ok.part holds25_72 0 615 (by decide +kernel))))

theorem holds24_56 : Block.ok 16 data24_56 :=
  Block.pass (b := (Block.add (Block.part data25_69 1258 2763) (Block.part data25_70 0 2951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_69 1258 2763 (by decide +kernel)) (Block.ok.part holds25_70 0 2951 (by decide +kernel)))
