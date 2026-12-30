module

public import PeakReview.Proofs.Edge16S092.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,197 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_14 1555 2448) (Block.part data21_15 0 1265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1555 2448 (by decide +kernel)) (Block.ok.part holds21_15 0 1265 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_13 1880 2122) (Block.part data21_14 0 1555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 1880 2122 (by decide +kernel)) (Block.ok.part holds21_14 0 1555 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_12 2193 1809) (Block.part data21_13 0 1880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2193 1809 (by decide +kernel)) (Block.ok.part holds21_13 0 1880 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_11 2616 1387) (Block.part data21_12 0 2193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2616 1387 (by decide +kernel)) (Block.ok.part holds21_12 0 2193 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_10 3112 890) (Block.part data21_11 0 2616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3112 890 (by decide +kernel)) (Block.ok.part holds21_11 0 2616 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_9 3752 251) (Block.part data21_10 0 3112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3752 251 (by decide +kernel)) (Block.ok.part holds21_10 0 3112 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.part data21_9 399 3353)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 399 3353 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_8 1077 2925) (Block.part data21_9 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1077 2925 (by decide +kernel)) (Block.ok.part holds21_9 0 399 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 1726 2277) (Block.part data21_8 0 1077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1726 2277 (by decide +kernel)) (Block.ok.part holds21_8 0 1077 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 2359 1643) (Block.part data21_7 0 1726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2359 1643 (by decide +kernel)) (Block.ok.part holds21_7 0 1726 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 3054 948) (Block.part data21_6 0 2359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3054 948 (by decide +kernel)) (Block.ok.part holds21_6 0 2359 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 3831 172) (Block.part data21_5 0 3054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3831 172 (by decide +kernel)) (Block.ok.part holds21_5 0 3054 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.part data21_4 834 2997)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 834 2997 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 1656 2346) (Block.part data21_4 0 834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1656 2346 (by decide +kernel)) (Block.ok.part holds21_4 0 834 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2374 1629) (Block.part data21_3 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2374 1629 (by decide +kernel)) (Block.ok.part holds21_3 0 1656 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2989 1013) (Block.part data21_2 0 2374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2989 1013 (by decide +kernel)) (Block.ok.part holds21_2 0 2374 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3485 517) (Block.part data21_1 0 2989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3485 517 (by decide +kernel)) (Block.ok.part holds21_1 0 2989 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3485)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3485 (by decide +kernel))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_56 3253 746) data20_57)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 3253 746 (by decide +kernel)) holds20_57)

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_55 2441 1559) (Block.part data20_56 0 3253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 2441 1559 (by decide +kernel)) (Block.ok.part holds20_56 0 3253 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_54 1673 2326) (Block.part data20_55 0 2441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 1673 2326 (by decide +kernel)) (Block.ok.part holds20_55 0 2441 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_53 948 3052) (Block.part data20_54 0 1673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 948 3052 (by decide +kernel)) (Block.ok.part holds20_54 0 1673 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_52 198 3801) (Block.part data20_53 0 948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 198 3801 (by decide +kernel)) (Block.ok.part holds20_53 0 948 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_50 3570 429) (Block.add data20_51 (Block.part data20_52 0 198)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 3570 429 (by decide +kernel)) (Block.ok.add holds20_51 (Block.ok.part holds20_52 0 198 (by decide +kernel))))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_49 2855 1145) (Block.part data20_50 0 3570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 2855 1145 (by decide +kernel)) (Block.ok.part holds20_50 0 3570 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_48 2163 1836) (Block.part data20_49 0 2855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 2163 1836 (by decide +kernel)) (Block.ok.part holds20_49 0 2855 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_47 1563 2437) (Block.part data20_48 0 2163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 1563 2437 (by decide +kernel)) (Block.ok.part holds20_48 0 2163 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_46 810 3189) (Block.part data20_47 0 1563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 810 3189 (by decide +kernel)) (Block.ok.part holds20_47 0 1563 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_44 3947 52) (Block.add data20_45 (Block.part data20_46 0 810)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 3947 52 (by decide +kernel)) (Block.ok.add holds20_45 (Block.ok.part holds20_46 0 810 (by decide +kernel))))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_43 3118 882) (Block.part data20_44 0 3947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 3118 882 (by decide +kernel)) (Block.ok.part holds20_44 0 3947 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_42 2405 1594) (Block.part data20_43 0 3118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 2405 1594 (by decide +kernel)) (Block.ok.part holds20_43 0 3118 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_41 1761 2239) (Block.part data20_42 0 2405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 1761 2239 (by decide +kernel)) (Block.ok.part holds20_42 0 2405 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_40 1188 2811) (Block.part data20_41 0 1761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 1188 2811 (by decide +kernel)) (Block.ok.part holds20_41 0 1761 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_39 640 3360) (Block.part data20_40 0 1188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 640 3360 (by decide +kernel)) (Block.ok.part holds20_40 0 1188 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_38 207 3792) (Block.part data20_39 0 640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 207 3792 (by decide +kernel)) (Block.ok.part holds20_39 0 640 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_36 3755 244) (Block.add data20_37 (Block.part data20_38 0 207)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 3755 244 (by decide +kernel)) (Block.ok.add holds20_37 (Block.ok.part holds20_38 0 207 (by decide +kernel))))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_35 3216 784) (Block.part data20_36 0 3755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 3216 784 (by decide +kernel)) (Block.ok.part holds20_36 0 3755 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_34 2688 1311) (Block.part data20_35 0 3216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 2688 1311 (by decide +kernel)) (Block.ok.part holds20_35 0 3216 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_33 2156 1844) (Block.part data20_34 0 2688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 2156 1844 (by decide +kernel)) (Block.ok.part holds20_34 0 2688 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_32 1710 2289) (Block.part data20_33 0 2156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 1710 2289 (by decide +kernel)) (Block.ok.part holds20_33 0 2156 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_31 1234 2766) (Block.part data20_32 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 1234 2766 (by decide +kernel)) (Block.ok.part holds20_32 0 1710 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_30 690 3309) (Block.part data20_31 0 1234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 690 3309 (by decide +kernel)) (Block.ok.part holds20_31 0 1234 (by decide +kernel)))
