module

public import PeakReview.Proofs.Edge16S048.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,062 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_33 : Block.ok 16 data26_33 :=
  Block.pass (b := (Block.add (Block.part data27_37 816 3140) (Block.part data27_38 0 84))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_37 816 3140 (by decide +kernel)) (Block.ok.part holds27_38 0 84 (by decide +kernel)))

theorem holds26_32 : Block.ok 16 data26_32 :=
  Block.pass (b := (Block.add (Block.part data27_36 1351 2605) (Block.part data27_37 0 816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_36 1351 2605 (by decide +kernel)) (Block.ok.part holds27_37 0 816 (by decide +kernel)))

theorem holds26_31 : Block.ok 16 data26_31 :=
  Block.pass (b := (Block.add (Block.part data27_35 1878 2077) (Block.part data27_36 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_35 1878 2077 (by decide +kernel)) (Block.ok.part holds27_36 0 1351 (by decide +kernel)))

theorem holds26_30 : Block.ok 16 data26_30 :=
  Block.pass (b := (Block.add (Block.part data27_34 2511 1445) (Block.part data27_35 0 1878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_34 2511 1445 (by decide +kernel)) (Block.ok.part holds27_35 0 1878 (by decide +kernel)))

theorem holds26_29 : Block.ok 16 data26_29 :=
  Block.pass (b := (Block.add (Block.part data27_33 3203 753) (Block.part data27_34 0 2511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_33 3203 753 (by decide +kernel)) (Block.ok.part holds27_34 0 2511 (by decide +kernel)))

theorem holds26_28 : Block.ok 16 data26_28 :=
  Block.pass (b := (Block.add (Block.part data27_32 3794 162) (Block.part data27_33 0 3203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_32 3794 162 (by decide +kernel)) (Block.ok.part holds27_33 0 3203 (by decide +kernel)))

theorem holds26_27 : Block.ok 16 data26_27 :=
  Block.pass (b := (Block.part data27_32 225 3569)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_32 225 3569 (by decide +kernel))

theorem holds26_26 : Block.ok 16 data26_26 :=
  Block.pass (b := (Block.add (Block.part data27_31 352 3604) (Block.part data27_32 0 225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_31 352 3604 (by decide +kernel)) (Block.ok.part holds27_32 0 225 (by decide +kernel)))

theorem holds26_25 : Block.ok 16 data26_25 :=
  Block.pass (b := (Block.add (Block.part data27_30 326 3630) (Block.part data27_31 0 352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_30 326 3630 (by decide +kernel)) (Block.ok.part holds27_31 0 352 (by decide +kernel)))

theorem holds26_24 : Block.ok 16 data26_24 :=
  Block.pass (b := (Block.add (Block.part data27_29 576 3379) (Block.part data27_30 0 326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_29 576 3379 (by decide +kernel)) (Block.ok.part holds27_30 0 326 (by decide +kernel)))

theorem holds26_23 : Block.ok 16 data26_23 :=
  Block.pass (b := (Block.add (Block.part data27_28 1365 2591) (Block.part data27_29 0 576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_28 1365 2591 (by decide +kernel)) (Block.ok.part holds27_29 0 576 (by decide +kernel)))

theorem holds26_22 : Block.ok 16 data26_22 :=
  Block.pass (b := (Block.add (Block.part data27_27 2200 1756) (Block.part data27_28 0 1365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_27 2200 1756 (by decide +kernel)) (Block.ok.part holds27_28 0 1365 (by decide +kernel)))

theorem holds26_21 : Block.ok 16 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_26 2207 1749) (Block.part data27_27 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_26 2207 1749 (by decide +kernel)) (Block.ok.part holds27_27 0 2200 (by decide +kernel)))

theorem holds26_20 : Block.ok 16 data26_20 :=
  Block.pass (b := (Block.add (Block.part data27_25 1568 2388) (Block.part data27_26 0 2207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_25 1568 2388 (by decide +kernel)) (Block.ok.part holds27_26 0 2207 (by decide +kernel)))

theorem holds26_19 : Block.ok 16 data26_19 :=
  Block.pass (b := (Block.add (Block.part data27_24 942 3014) (Block.part data27_25 0 1568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_24 942 3014 (by decide +kernel)) (Block.ok.part holds27_25 0 1568 (by decide +kernel)))

theorem holds26_18 : Block.ok 16 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_23 156 3799) (Block.part data27_24 0 942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_23 156 3799 (by decide +kernel)) (Block.ok.part holds27_24 0 942 (by decide +kernel)))

theorem holds26_17 : Block.ok 16 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_21 3276 680) (Block.add data27_22 (Block.part data27_23 0 156)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_21 3276 680 (by decide +kernel)) (Block.ok.add holds27_22 (Block.ok.part holds27_23 0 156 (by decide +kernel))))

theorem holds26_16 : Block.ok 16 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_20 2318 1638) (Block.part data27_21 0 3276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_20 2318 1638 (by decide +kernel)) (Block.ok.part holds27_21 0 3276 (by decide +kernel)))

theorem holds26_15 : Block.ok 16 data26_15 :=
  Block.pass (b := (Block.add (Block.part data27_19 1236 2720) (Block.part data27_20 0 2318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_19 1236 2720 (by decide +kernel)) (Block.ok.part holds27_20 0 2318 (by decide +kernel)))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_18 13 3943) (Block.part data27_19 0 1236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_18 13 3943 (by decide +kernel)) (Block.ok.part holds27_19 0 1236 (by decide +kernel)))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_16 2659 1297) (Block.add data27_17 (Block.part data27_18 0 13)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_16 2659 1297 (by decide +kernel)) (Block.ok.add holds27_17 (Block.ok.part holds27_18 0 13 (by decide +kernel))))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_15 1383 2573) (Block.part data27_16 0 2659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 1383 2573 (by decide +kernel)) (Block.ok.part holds27_16 0 2659 (by decide +kernel)))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_14 171 3785) (Block.part data27_15 0 1383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 171 3785 (by decide +kernel)) (Block.ok.part holds27_15 0 1383 (by decide +kernel)))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_12 2696 1260) (Block.add data27_13 (Block.part data27_14 0 171)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_12 2696 1260 (by decide +kernel)) (Block.ok.add holds27_13 (Block.ok.part holds27_14 0 171 (by decide +kernel))))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_11 1376 2579) (Block.part data27_12 0 2696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 1376 2579 (by decide +kernel)) (Block.ok.part holds27_12 0 2696 (by decide +kernel)))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_10 103 3853) (Block.part data27_11 0 1376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 103 3853 (by decide +kernel)) (Block.ok.part holds27_11 0 1376 (by decide +kernel)))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_8 2652 1304) (Block.add data27_9 (Block.part data27_10 0 103)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 2652 1304 (by decide +kernel)) (Block.ok.add holds27_9 (Block.ok.part holds27_10 0 103 (by decide +kernel))))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_7 1210 2746) (Block.part data27_8 0 2652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 1210 2746 (by decide +kernel)) (Block.ok.part holds27_8 0 2652 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_5 3852 103) (Block.add data27_6 (Block.part data27_7 0 1210)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 3852 103 (by decide +kernel)) (Block.ok.add holds27_6 (Block.ok.part holds27_7 0 1210 (by decide +kernel))))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_4 2648 1308) (Block.part data27_5 0 3852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 2648 1308 (by decide +kernel)) (Block.ok.part holds27_5 0 3852 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_3 1611 2345) (Block.part data27_4 0 2648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 1611 2345 (by decide +kernel)) (Block.ok.part holds27_4 0 2648 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_2 762 3194) (Block.part data27_3 0 1611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 762 3194 (by decide +kernel)) (Block.ok.part holds27_3 0 1611 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_1 257 3699) (Block.part data27_2 0 762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 257 3699 (by decide +kernel)) (Block.ok.part holds27_2 0 762 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.add data27_0 (Block.part data27_1 0 257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds27_0 (Block.ok.part holds27_1 0 257 (by decide +kernel)))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.part data26_37 226 3706)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_37 226 3706 (by decide +kernel))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part data26_36 505 3426) (Block.part data26_37 0 226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_36 505 3426 (by decide +kernel)) (Block.ok.part holds26_37 0 226 (by decide +kernel)))

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part data26_35 973 2958) (Block.part data26_36 0 505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_35 973 2958 (by decide +kernel)) (Block.ok.part holds26_36 0 505 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part data26_34 1522 2409) (Block.part data26_35 0 973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_34 1522 2409 (by decide +kernel)) (Block.ok.part holds26_35 0 973 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part data26_33 1899 2033) (Block.part data26_34 0 1522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_33 1899 2033 (by decide +kernel)) (Block.ok.part holds26_34 0 1522 (by decide +kernel)))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part data26_32 2222 1709) (Block.part data26_33 0 1899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_32 2222 1709 (by decide +kernel)) (Block.ok.part holds26_33 0 1899 (by decide +kernel)))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part data26_31 2346 1585) (Block.part data26_32 0 2222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_31 2346 1585 (by decide +kernel)) (Block.ok.part holds26_32 0 2222 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part data26_30 2432 1499) (Block.part data26_31 0 2346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_30 2432 1499 (by decide +kernel)) (Block.ok.part holds26_31 0 2346 (by decide +kernel)))
