module

public import PeakReview.Proofs.Edge16S110S007.Part00034

/-! Terminal root 16. The kernel checks every transition on 162,577 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_7 3887 144) (Block.add data4_8 (Block.part data4_9 0 274)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3887 144 (by decide +kernel)) (Block.ok.add holds4_8 (Block.ok.part holds4_9 0 274 (by decide +kernel))))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 3403 628) (Block.part data4_7 0 3887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3403 628 (by decide +kernel)) (Block.ok.part holds4_7 0 3887 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 2756 1275) (Block.part data4_6 0 3403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2756 1275 (by decide +kernel)) (Block.ok.part holds4_6 0 3403 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 2235 1796) (Block.part data4_5 0 2756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2235 1796 (by decide +kernel)) (Block.ok.part holds4_5 0 2756 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 1736 2295) (Block.part data4_4 0 2235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1736 2295 (by decide +kernel)) (Block.ok.part holds4_4 0 2235 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1058 2973) (Block.part data4_3 0 1736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1058 2973 (by decide +kernel)) (Block.ok.part holds4_3 0 1736 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 533 3498) (Block.part data4_2 0 1058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 533 3498 (by decide +kernel)) (Block.ok.part holds4_2 0 1058 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 533 (by decide +kernel)))

theorem holds2_17 : Block.ok 16 data2_17 :=
  Block.pass (b := (Block.add (Block.part data3_18 3426 557) data3_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_18 3426 557 (by decide +kernel)) holds3_19)

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.add (Block.part data3_17 2935 1048) (Block.part data3_18 0 3426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_17 2935 1048 (by decide +kernel)) (Block.ok.part holds3_18 0 3426 (by decide +kernel)))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_16 2426 1557) (Block.part data3_17 0 2935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 2426 1557 (by decide +kernel)) (Block.ok.part holds3_17 0 2935 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_15 1898 2085) (Block.part data3_16 0 2426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 1898 2085 (by decide +kernel)) (Block.ok.part holds3_16 0 2426 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_14 1430 2553) (Block.part data3_15 0 1898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 1430 2553 (by decide +kernel)) (Block.ok.part holds3_15 0 1898 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 967 3016) (Block.part data3_14 0 1430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 967 3016 (by decide +kernel)) (Block.ok.part holds3_14 0 1430 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 561 3422) (Block.part data3_13 0 967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 561 3422 (by decide +kernel)) (Block.ok.part holds3_13 0 967 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 120 3863) (Block.part data3_12 0 561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 120 3863 (by decide +kernel)) (Block.ok.part holds3_12 0 561 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 3636 347) (Block.add data3_10 (Block.part data3_11 0 120)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3636 347 (by decide +kernel)) (Block.ok.add holds3_10 (Block.ok.part holds3_11 0 120 (by decide +kernel))))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 3221 762) (Block.part data3_9 0 3636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3221 762 (by decide +kernel)) (Block.ok.part holds3_9 0 3636 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 2747 1236) (Block.part data3_8 0 3221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2747 1236 (by decide +kernel)) (Block.ok.part holds3_8 0 3221 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 2305 1678) (Block.part data3_7 0 2747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2305 1678 (by decide +kernel)) (Block.ok.part holds3_7 0 2747 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 1952 2031) (Block.part data3_6 0 2305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1952 2031 (by decide +kernel)) (Block.ok.part holds3_6 0 2305 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1561 2422) (Block.part data3_5 0 1952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1561 2422 (by decide +kernel)) (Block.ok.part holds3_5 0 1952 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1216 2767) (Block.part data3_4 0 1561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1216 2767 (by decide +kernel)) (Block.ok.part holds3_4 0 1561 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 790 3193) (Block.part data3_3 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 790 3193 (by decide +kernel)) (Block.ok.part holds3_3 0 1216 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 333 3650) (Block.part data3_2 0 790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 333 3650 (by decide +kernel)) (Block.ok.part holds3_2 0 790 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 333 (by decide +kernel)))

theorem holds1_15 : Block.ok 16 data1_15 :=
  Block.pass (b := (Block.add (Block.part data2_16 3270 583) data2_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_16 3270 583 (by decide +kernel)) holds2_17)

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_15 2727 1126) (Block.part data2_16 0 3270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_15 2727 1126 (by decide +kernel)) (Block.ok.part holds2_16 0 3270 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_14 2115 1738) (Block.part data2_15 0 2727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 2115 1738 (by decide +kernel)) (Block.ok.part holds2_15 0 2727 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_13 1634 2220) (Block.part data2_14 0 2115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 1634 2220 (by decide +kernel)) (Block.ok.part holds2_14 0 2115 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 1354 2499) (Block.part data2_13 0 1634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 1354 2499 (by decide +kernel)) (Block.ok.part holds2_13 0 1634 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 918 2935) (Block.part data2_12 0 1354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 918 2935 (by decide +kernel)) (Block.ok.part holds2_12 0 1354 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 331 3522) (Block.part data2_11 0 918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 331 3522 (by decide +kernel)) (Block.ok.part holds2_11 0 918 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 3652 202) (Block.add data2_9 (Block.part data2_10 0 331)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3652 202 (by decide +kernel)) (Block.ok.add holds2_9 (Block.ok.part holds2_10 0 331 (by decide +kernel))))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 3191 662) (Block.part data2_8 0 3652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3191 662 (by decide +kernel)) (Block.ok.part holds2_8 0 3652 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 2661 1192) (Block.part data2_7 0 3191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2661 1192 (by decide +kernel)) (Block.ok.part holds2_7 0 3191 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 2290 1563) (Block.part data2_6 0 2661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2290 1563 (by decide +kernel)) (Block.ok.part holds2_6 0 2661 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1899 1955) (Block.part data2_5 0 2290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1899 1955 (by decide +kernel)) (Block.ok.part holds2_5 0 2290 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1445 2408) (Block.part data2_4 0 1899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1445 2408 (by decide +kernel)) (Block.ok.part holds2_4 0 1899 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 1072 2781) (Block.part data2_3 0 1445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1072 2781 (by decide +kernel)) (Block.ok.part holds2_3 0 1445 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 477 3376) (Block.part data2_2 0 1072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 477 3376 (by decide +kernel)) (Block.ok.part holds2_2 0 1072 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 477 (by decide +kernel)))
