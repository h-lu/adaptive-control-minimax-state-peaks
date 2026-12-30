module

public import PeakReview.Proofs.Edge16S071.Part00006

/-! Terminal root 16. The kernel checks every transition on 163,803 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S071
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.part data22_7 490 3182)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 490 3182 (by decide +kernel))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_6 1315 2356) (Block.part data22_7 0 490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1315 2356 (by decide +kernel)) (Block.ok.part holds22_7 0 490 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_5 2330 1342) (Block.part data22_6 0 1315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2330 1342 (by decide +kernel)) (Block.ok.part holds22_6 0 1315 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_4 3291 380) (Block.part data22_5 0 2330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3291 380 (by decide +kernel)) (Block.ok.part holds22_5 0 2330 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.part data22_4 839 2452)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 839 2452 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_3 2015 1657) (Block.part data22_4 0 839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2015 1657 (by decide +kernel)) (Block.ok.part holds22_4 0 839 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_2 3263 408) (Block.part data22_3 0 2015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3263 408 (by decide +kernel)) (Block.ok.part holds22_3 0 2015 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.part data22_2 609 2654)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 609 2654 (by decide +kernel))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 1808 1864) (Block.part data22_2 0 609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1808 1864 (by decide +kernel)) (Block.ok.part holds22_2 0 609 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_0 3277 394) (Block.part data22_1 0 1808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3277 394 (by decide +kernel)) (Block.ok.part holds22_1 0 1808 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.part data22_0 1596 1681)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 1596 1681 (by decide +kernel))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 1596)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 1596 (by decide +kernel))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.part data21_11 944 2860)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_11 944 2860 (by decide +kernel))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_10 1898 1905) (Block.part data21_11 0 944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 1898 1905 (by decide +kernel)) (Block.ok.part holds21_11 0 944 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 2909 895) (Block.part data21_10 0 1898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2909 895 (by decide +kernel)) (Block.ok.part holds21_10 0 1898 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.part data21_9 140 2769)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 140 2769 (by decide +kernel))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 1039 2764) (Block.part data21_9 0 140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1039 2764 (by decide +kernel)) (Block.ok.part holds21_9 0 140 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 1841 1963) (Block.part data21_8 0 1039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1841 1963 (by decide +kernel)) (Block.ok.part holds21_8 0 1039 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_6 2675 1128) (Block.part data21_7 0 1841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2675 1128 (by decide +kernel)) (Block.ok.part holds21_7 0 1841 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 3416 388) (Block.part data21_6 0 2675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3416 388 (by decide +kernel)) (Block.ok.part holds21_6 0 2675 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.part data21_5 360 3056)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 360 3056 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 1086 2717) (Block.part data21_5 0 360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1086 2717 (by decide +kernel)) (Block.ok.part holds21_5 0 360 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 1915 1889) (Block.part data21_4 0 1086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1915 1889 (by decide +kernel)) (Block.ok.part holds21_4 0 1086 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2765 1038) (Block.part data21_3 0 1915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2765 1038 (by decide +kernel)) (Block.ok.part holds21_3 0 1915 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_2 82 2683)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 82 2683 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1373 2431) (Block.part data21_2 0 82))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1373 2431 (by decide +kernel)) (Block.ok.part holds21_2 0 82 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2597 1206) (Block.part data21_1 0 1373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2597 1206 (by decide +kernel)) (Block.ok.part holds21_1 0 1373 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2597)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2597 (by decide +kernel))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.part data20_15 1063 2927)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_15 1063 2927 (by decide +kernel))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_14 1925 2065) (Block.part data20_15 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1925 2065 (by decide +kernel)) (Block.ok.part holds20_15 0 1063 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_13 2871 1119) (Block.part data20_14 0 1925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2871 1119 (by decide +kernel)) (Block.ok.part holds20_14 0 1925 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_12 3949 41) (Block.part data20_13 0 2871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3949 41 (by decide +kernel)) (Block.ok.part holds20_13 0 2871 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.part data20_12 1084 2865)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_12 1084 2865 (by decide +kernel))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_11 2151 1839) (Block.part data20_12 0 1084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2151 1839 (by decide +kernel)) (Block.ok.part holds20_12 0 1084 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_10 3204 786) (Block.part data20_11 0 2151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3204 786 (by decide +kernel)) (Block.ok.part holds20_11 0 2151 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.part data20_10 240 2964)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_10 240 2964 (by decide +kernel))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_9 1221 2769) (Block.part data20_10 0 240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1221 2769 (by decide +kernel)) (Block.ok.part holds20_10 0 240 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_8 2141 1849) (Block.part data20_9 0 1221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2141 1849 (by decide +kernel)) (Block.ok.part holds20_9 0 1221 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_7 2890 1100) (Block.part data20_8 0 2141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2890 1100 (by decide +kernel)) (Block.ok.part holds20_8 0 2141 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_6 3705 285) (Block.part data20_7 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3705 285 (by decide +kernel)) (Block.ok.part holds20_7 0 2890 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.part data20_6 406 3299)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_6 406 3299 (by decide +kernel))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 1121 2869) (Block.part data20_6 0 406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1121 2869 (by decide +kernel)) (Block.ok.part holds20_6 0 406 (by decide +kernel)))
