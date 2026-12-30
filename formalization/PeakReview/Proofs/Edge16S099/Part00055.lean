module

public import PeakReview.Proofs.Edge16S099.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,042 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_18 3041 910) (Block.part data22_19 0 3339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 3041 910 (by decide +kernel)) (Block.ok.part holds22_19 0 3339 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_17 2564 1387) (Block.part data22_18 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2564 1387 (by decide +kernel)) (Block.ok.part holds22_18 0 3041 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_16 2129 1823) (Block.part data22_17 0 2564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2129 1823 (by decide +kernel)) (Block.ok.part holds22_17 0 2564 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_15 1825 2126) (Block.part data22_16 0 2129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1825 2126 (by decide +kernel)) (Block.ok.part holds22_16 0 2129 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_14 1617 2334) (Block.part data22_15 0 1825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1617 2334 (by decide +kernel)) (Block.ok.part holds22_15 0 1825 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_13 1421 2530) (Block.part data22_14 0 1617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 1421 2530 (by decide +kernel)) (Block.ok.part holds22_14 0 1617 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_12 1261 2690) (Block.part data22_13 0 1421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1261 2690 (by decide +kernel)) (Block.ok.part holds22_13 0 1421 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_11 1120 2832) (Block.part data22_12 0 1261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1120 2832 (by decide +kernel)) (Block.ok.part holds22_12 0 1261 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_10 1009 2942) (Block.part data22_11 0 1120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1009 2942 (by decide +kernel)) (Block.ok.part holds22_11 0 1120 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_9 981 2970) (Block.part data22_10 0 1009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 981 2970 (by decide +kernel)) (Block.ok.part holds22_10 0 1009 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_8 859 3092) (Block.part data22_9 0 981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 859 3092 (by decide +kernel)) (Block.ok.part holds22_9 0 981 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 1183 2768) (Block.part data22_8 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1183 2768 (by decide +kernel)) (Block.ok.part holds22_8 0 859 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 1505 2446) (Block.part data22_7 0 1183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1505 2446 (by decide +kernel)) (Block.ok.part holds22_7 0 1183 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 1883 2069) (Block.part data22_6 0 1505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1883 2069 (by decide +kernel)) (Block.ok.part holds22_6 0 1505 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 2184 1767) (Block.part data22_5 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2184 1767 (by decide +kernel)) (Block.ok.part holds22_5 0 1883 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2576 1375) (Block.part data22_4 0 2184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2576 1375 (by decide +kernel)) (Block.ok.part holds22_4 0 2184 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2967 984) (Block.part data22_3 0 2576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2967 984 (by decide +kernel)) (Block.ok.part holds22_3 0 2576 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3344 607) (Block.part data22_2 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3344 607 (by decide +kernel)) (Block.ok.part holds22_2 0 2967 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3777 174) (Block.part data22_1 0 3344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3777 174 (by decide +kernel)) (Block.ok.part holds22_1 0 3344 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3777)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3777 (by decide +kernel))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.part data21_26 137 3881)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_26 137 3881 (by decide +kernel))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_25 113 3904) (Block.part data21_26 0 137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 113 3904 (by decide +kernel)) (Block.ok.part holds21_26 0 137 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_24 12 4006) (Block.part data21_25 0 113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 12 4006 (by decide +kernel)) (Block.ok.part holds21_25 0 113 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_22 3944 73) (Block.add data21_23 (Block.part data21_24 0 12)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3944 73 (by decide +kernel)) (Block.ok.add holds21_23 (Block.ok.part holds21_24 0 12 (by decide +kernel))))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_21 3863 155) (Block.part data21_22 0 3944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 3863 155 (by decide +kernel)) (Block.ok.part holds21_22 0 3944 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_20 3848 169) (Block.part data21_21 0 3863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 3848 169 (by decide +kernel)) (Block.ok.part holds21_21 0 3863 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_19 3868 149) (Block.part data21_20 0 3848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 3868 149 (by decide +kernel)) (Block.ok.part holds21_20 0 3848 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_18 3905 113) (Block.part data21_19 0 3868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 3905 113 (by decide +kernel)) (Block.ok.part holds21_19 0 3868 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_17 3931 86) (Block.part data21_18 0 3905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3931 86 (by decide +kernel)) (Block.ok.part holds21_18 0 3905 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_16 3799 219) (Block.part data21_17 0 3931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3799 219 (by decide +kernel)) (Block.ok.part holds21_17 0 3931 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_15 3603 414) (Block.part data21_16 0 3799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3603 414 (by decide +kernel)) (Block.ok.part holds21_16 0 3799 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_14 3408 609) (Block.part data21_15 0 3603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 3408 609 (by decide +kernel)) (Block.ok.part holds21_15 0 3603 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_13 3314 704) (Block.part data21_14 0 3408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3314 704 (by decide +kernel)) (Block.ok.part holds21_14 0 3408 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_12 3304 713) (Block.part data21_13 0 3314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3304 713 (by decide +kernel)) (Block.ok.part holds21_13 0 3314 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_11 3382 635) (Block.part data21_12 0 3304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3382 635 (by decide +kernel)) (Block.ok.part holds21_12 0 3304 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_10 3511 507) (Block.part data21_11 0 3382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3511 507 (by decide +kernel)) (Block.ok.part holds21_11 0 3382 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_9 3625 392) (Block.part data21_10 0 3511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3625 392 (by decide +kernel)) (Block.ok.part holds21_10 0 3511 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 3756 262) (Block.part data21_9 0 3625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3756 262 (by decide +kernel)) (Block.ok.part holds21_9 0 3625 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.part data21_8 340 3416)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 340 3416 (by decide +kernel))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 1063 2954) (Block.part data21_8 0 340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1063 2954 (by decide +kernel)) (Block.ok.part holds21_8 0 340 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 1585 2432) (Block.part data21_7 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1585 2432 (by decide +kernel)) (Block.ok.part holds21_7 0 1063 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 2170 1848) (Block.part data21_6 0 1585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2170 1848 (by decide +kernel)) (Block.ok.part holds21_6 0 1585 (by decide +kernel)))
