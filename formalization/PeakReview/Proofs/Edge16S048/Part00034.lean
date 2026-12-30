module

public import PeakReview.Proofs.Edge16S048.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,301 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_15 552 3373) (Block.part data25_16 0 1025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 552 3373 (by decide +kernel)) (Block.ok.part holds25_16 0 1025 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_13 3635 290) (Block.add data25_14 (Block.part data25_15 0 552)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 3635 290 (by decide +kernel)) (Block.ok.add holds25_14 (Block.ok.part holds25_15 0 552 (by decide +kernel))))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_12 2481 1444) (Block.part data25_13 0 3635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 2481 1444 (by decide +kernel)) (Block.ok.part holds25_13 0 3635 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_11 1163 2762) (Block.part data25_12 0 2481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 1163 2762 (by decide +kernel)) (Block.ok.part holds25_12 0 2481 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_9 3682 243) (Block.add data25_10 (Block.part data25_11 0 1163)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 3682 243 (by decide +kernel)) (Block.ok.add holds25_10 (Block.ok.part holds25_11 0 1163 (by decide +kernel))))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_8 2179 1746) (Block.part data25_9 0 3682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 2179 1746 (by decide +kernel)) (Block.ok.part holds25_9 0 3682 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_7 616 3309) (Block.part data25_8 0 2179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 616 3309 (by decide +kernel)) (Block.ok.part holds25_8 0 2179 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_5 2890 1035) (Block.add data25_6 (Block.part data25_7 0 616)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 2890 1035 (by decide +kernel)) (Block.ok.add holds25_6 (Block.ok.part holds25_7 0 616 (by decide +kernel))))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_4 1161 2764) (Block.part data25_5 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1161 2764 (by decide +kernel)) (Block.ok.part holds25_5 0 2890 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 3477 448) (Block.add data25_3 (Block.part data25_4 0 1161)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 3477 448 (by decide +kernel)) (Block.ok.add holds25_3 (Block.ok.part holds25_4 0 1161 (by decide +kernel))))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 1836 2089) (Block.part data25_2 0 3477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 1836 2089 (by decide +kernel)) (Block.ok.part holds25_2 0 3477 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 1836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 1836 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_26 3140 759) data24_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 3140 759 (by decide +kernel)) holds24_27)

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_25 2743 1155) (Block.part data24_26 0 3140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 2743 1155 (by decide +kernel)) (Block.ok.part holds24_26 0 3140 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_24 2742 1157) (Block.part data24_25 0 2743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 2742 1157 (by decide +kernel)) (Block.ok.part holds24_25 0 2743 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_23 2798 1100) (Block.part data24_24 0 2742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 2798 1100 (by decide +kernel)) (Block.ok.part holds24_24 0 2742 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_22 2880 1019) (Block.part data24_23 0 2798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 2880 1019 (by decide +kernel)) (Block.ok.part holds24_23 0 2798 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_21 2935 963) (Block.part data24_22 0 2880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 2935 963 (by decide +kernel)) (Block.ok.part holds24_22 0 2880 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_20 2872 1027) (Block.part data24_21 0 2935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 2872 1027 (by decide +kernel)) (Block.ok.part holds24_21 0 2935 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_19 2930 968) (Block.part data24_20 0 2872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 2930 968 (by decide +kernel)) (Block.ok.part holds24_20 0 2872 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_18 3002 897) (Block.part data24_19 0 2930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 3002 897 (by decide +kernel)) (Block.ok.part holds24_19 0 2930 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_17 3114 784) (Block.part data24_18 0 3002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 3114 784 (by decide +kernel)) (Block.ok.part holds24_18 0 3002 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_16 3308 591) (Block.part data24_17 0 3114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 3308 591 (by decide +kernel)) (Block.ok.part holds24_17 0 3114 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_15 3297 601) (Block.part data24_16 0 3308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 3297 601 (by decide +kernel)) (Block.ok.part holds24_16 0 3308 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_14 3189 710) (Block.part data24_15 0 3297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 3189 710 (by decide +kernel)) (Block.ok.part holds24_15 0 3297 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_13 3080 819) (Block.part data24_14 0 3189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 3080 819 (by decide +kernel)) (Block.ok.part holds24_14 0 3189 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_12 2788 1110) (Block.part data24_13 0 3080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 2788 1110 (by decide +kernel)) (Block.ok.part holds24_13 0 3080 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_11 2805 1094) (Block.part data24_12 0 2788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 2805 1094 (by decide +kernel)) (Block.ok.part holds24_12 0 2788 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_10 2737 1161) (Block.part data24_11 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 2737 1161 (by decide +kernel)) (Block.ok.part holds24_11 0 2805 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_9 2643 1256) (Block.part data24_10 0 2737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 2643 1256 (by decide +kernel)) (Block.ok.part holds24_10 0 2737 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_8 2075 1823) (Block.part data24_9 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 2075 1823 (by decide +kernel)) (Block.ok.part holds24_9 0 2643 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 1433 2466) (Block.part data24_8 0 2075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 1433 2466 (by decide +kernel)) (Block.ok.part holds24_8 0 2075 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_6 1248 2650) (Block.part data24_7 0 1433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1248 2650 (by decide +kernel)) (Block.ok.part holds24_7 0 1433 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_5 1384 2515) (Block.part data24_6 0 1248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1384 2515 (by decide +kernel)) (Block.ok.part holds24_6 0 1248 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 857 3041) (Block.part data24_5 0 1384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 857 3041 (by decide +kernel)) (Block.ok.part holds24_5 0 1384 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 620 3279) (Block.part data24_4 0 857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 620 3279 (by decide +kernel)) (Block.ok.part holds24_4 0 857 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 505 3393) (Block.part data24_3 0 620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 505 3393 (by decide +kernel)) (Block.ok.part holds24_3 0 620 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 324 3575) (Block.part data24_2 0 505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 324 3575 (by decide +kernel)) (Block.ok.part holds24_2 0 505 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 324 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.part data23_26 175 3851)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_26 175 3851 (by decide +kernel))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_25 487 3539) (Block.part data23_26 0 175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 487 3539 (by decide +kernel)) (Block.ok.part holds23_26 0 175 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_24 992 3034) (Block.part data23_25 0 487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 992 3034 (by decide +kernel)) (Block.ok.part holds23_25 0 487 (by decide +kernel)))
