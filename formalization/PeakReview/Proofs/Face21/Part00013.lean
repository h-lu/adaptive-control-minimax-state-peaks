module

public import PeakReview.Proofs.Face21.Part00006

/-! Terminal root 21. The kernel checks every transition on 161,122 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face21
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds29_2 : Block.ok 21 data29_2 :=
  Block.pass (b := (Block.add (Block.part data30_1 2008 1219) (Block.part data30_2 0 1618))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 2008 1219 (by decide +kernel)) (Block.ok.part holds30_2 0 1618 (by decide +kernel)))

theorem holds29_1 : Block.ok 21 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_0 2369 857) (Block.part data30_1 0 2008))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 2369 857 (by decide +kernel)) (Block.ok.part holds30_1 0 2008 (by decide +kernel)))

theorem holds29_0 : Block.ok 21 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 2369)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 2369 (by decide +kernel))

theorem holds28_9 : Block.ok 21 data28_9 :=
  Block.pass (b := (Block.add (Block.part data29_8 2790 455) data29_9)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_8 2790 455 (by decide +kernel)) holds29_9)

theorem holds28_8 : Block.ok 21 data28_8 :=
  Block.pass (b := (Block.add (Block.part data29_7 2384 862) (Block.part data29_8 0 2790))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_7 2384 862 (by decide +kernel)) (Block.ok.part holds29_8 0 2790 (by decide +kernel)))

theorem holds28_7 : Block.ok 21 data28_7 :=
  Block.pass (b := (Block.add (Block.part data29_6 1987 1258) (Block.part data29_7 0 2384))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_6 1987 1258 (by decide +kernel)) (Block.ok.part holds29_7 0 2384 (by decide +kernel)))

theorem holds28_6 : Block.ok 21 data28_6 :=
  Block.pass (b := (Block.add (Block.part data29_5 1987 1258) (Block.part data29_6 0 1987))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_5 1987 1258 (by decide +kernel)) (Block.ok.part holds29_6 0 1987 (by decide +kernel)))

theorem holds28_5 : Block.ok 21 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_4 2114 1132) (Block.part data29_5 0 1987))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_4 2114 1132 (by decide +kernel)) (Block.ok.part holds29_5 0 1987 (by decide +kernel)))

theorem holds28_4 : Block.ok 21 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_3 2215 1030) (Block.part data29_4 0 2114))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 2215 1030 (by decide +kernel)) (Block.ok.part holds29_4 0 2114 (by decide +kernel)))

theorem holds28_3 : Block.ok 21 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_2 2143 1103) (Block.part data29_3 0 2215))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 2143 1103 (by decide +kernel)) (Block.ok.part holds29_3 0 2215 (by decide +kernel)))

theorem holds28_2 : Block.ok 21 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_1 2111 1134) (Block.part data29_2 0 2143))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 2111 1134 (by decide +kernel)) (Block.ok.part holds29_2 0 2143 (by decide +kernel)))

theorem holds28_1 : Block.ok 21 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 2204 1041) (Block.part data29_1 0 2111))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 2204 1041 (by decide +kernel)) (Block.ok.part holds29_1 0 2111 (by decide +kernel)))

theorem holds28_0 : Block.ok 21 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 2204)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 2204 (by decide +kernel))

theorem holds27_9 : Block.ok 21 data27_9 :=
  Block.pass (b := (Block.add (Block.part data28_8 2966 507) data28_9)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_8 2966 507 (by decide +kernel)) holds28_9)

theorem holds27_8 : Block.ok 21 data27_8 :=
  Block.pass (b := (Block.add (Block.part data28_7 2642 830) (Block.part data28_8 0 2966))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_7 2642 830 (by decide +kernel)) (Block.ok.part holds28_8 0 2966 (by decide +kernel)))

theorem holds27_7 : Block.ok 21 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_6 2541 932) (Block.part data28_7 0 2642))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 2541 932 (by decide +kernel)) (Block.ok.part holds28_7 0 2642 (by decide +kernel)))

theorem holds27_6 : Block.ok 21 data27_6 :=
  Block.pass (b := (Block.add (Block.part data28_5 2519 953) (Block.part data28_6 0 2541))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 2519 953 (by decide +kernel)) (Block.ok.part holds28_6 0 2541 (by decide +kernel)))

theorem holds27_5 : Block.ok 21 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_4 2434 1039) (Block.part data28_5 0 2519))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 2434 1039 (by decide +kernel)) (Block.ok.part holds28_5 0 2519 (by decide +kernel)))

theorem holds27_4 : Block.ok 21 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_3 2284 1189) (Block.part data28_4 0 2434))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 2284 1189 (by decide +kernel)) (Block.ok.part holds28_4 0 2434 (by decide +kernel)))

theorem holds27_3 : Block.ok 21 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_2 2319 1153) (Block.part data28_3 0 2284))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 2319 1153 (by decide +kernel)) (Block.ok.part holds28_3 0 2284 (by decide +kernel)))

theorem holds27_2 : Block.ok 21 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_1 2410 1063) (Block.part data28_2 0 2319))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 2410 1063 (by decide +kernel)) (Block.ok.part holds28_2 0 2319 (by decide +kernel)))

theorem holds27_1 : Block.ok 21 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_0 2848 624) (Block.part data28_1 0 2410))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 2848 624 (by decide +kernel)) (Block.ok.part holds28_1 0 2410 (by decide +kernel)))

theorem holds27_0 : Block.ok 21 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 2848)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 2848 (by decide +kernel))

theorem holds26_8 : Block.ok 21 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_8 2756 513) data27_9)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 2756 513 (by decide +kernel)) holds27_9)

theorem holds26_7 : Block.ok 21 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_7 2150 1118) (Block.part data27_8 0 2756))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 2150 1118 (by decide +kernel)) (Block.ok.part holds27_8 0 2756 (by decide +kernel)))

theorem holds26_6 : Block.ok 21 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_6 1674 1595) (Block.part data27_7 0 2150))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 1674 1595 (by decide +kernel)) (Block.ok.part holds27_7 0 2150 (by decide +kernel)))

theorem holds26_5 : Block.ok 21 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_5 1372 1896) (Block.part data27_6 0 1674))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 1372 1896 (by decide +kernel)) (Block.ok.part holds27_6 0 1674 (by decide +kernel)))

theorem holds26_4 : Block.ok 21 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_4 966 2303) (Block.part data27_5 0 1372))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 966 2303 (by decide +kernel)) (Block.ok.part holds27_5 0 1372 (by decide +kernel)))

theorem holds26_3 : Block.ok 21 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_3 537 2732) (Block.part data27_4 0 966))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 537 2732 (by decide +kernel)) (Block.ok.part holds27_4 0 966 (by decide +kernel)))

theorem holds26_2 : Block.ok 21 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_2 266 3002) (Block.part data27_3 0 537))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 266 3002 (by decide +kernel)) (Block.ok.part holds27_3 0 537 (by decide +kernel)))

theorem holds26_1 : Block.ok 21 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_1 89 3180) (Block.part data27_2 0 266))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 89 3180 (by decide +kernel)) (Block.ok.part holds27_2 0 266 (by decide +kernel)))

theorem holds26_0 : Block.ok 21 data26_0 :=
  Block.pass (b := (Block.add data27_0 (Block.part data27_1 0 89))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add holds27_0 (Block.ok.part holds27_1 0 89 (by decide +kernel)))

theorem holds25_7 : Block.ok 21 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_7 2828 416) data26_8)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 2828 416 (by decide +kernel)) holds26_8)

theorem holds25_6 : Block.ok 21 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_6 2401 843) (Block.part data26_7 0 2828))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 2401 843 (by decide +kernel)) (Block.ok.part holds26_7 0 2828 (by decide +kernel)))

theorem holds25_5 : Block.ok 21 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_5 1996 1248) (Block.part data26_6 0 2401))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 1996 1248 (by decide +kernel)) (Block.ok.part holds26_6 0 2401 (by decide +kernel)))

theorem holds25_4 : Block.ok 21 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_4 1512 1731) (Block.part data26_5 0 1996))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 1512 1731 (by decide +kernel)) (Block.ok.part holds26_5 0 1996 (by decide +kernel)))

theorem holds25_3 : Block.ok 21 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_3 911 2333) (Block.part data26_4 0 1512))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 911 2333 (by decide +kernel)) (Block.ok.part holds26_4 0 1512 (by decide +kernel)))

theorem holds25_2 : Block.ok 21 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 435 2809) (Block.part data26_3 0 911))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 435 2809 (by decide +kernel)) (Block.ok.part holds26_3 0 911 (by decide +kernel)))

theorem holds25_1 : Block.ok 21 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 218 3026) (Block.part data26_2 0 435))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 218 3026 (by decide +kernel)) (Block.ok.part holds26_2 0 435 (by decide +kernel)))

theorem holds25_0 : Block.ok 21 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 218))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 218 (by decide +kernel)))

theorem holds24_6 : Block.ok 21 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_6 2880 414) data25_7)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 2880 414 (by decide +kernel)) holds25_7)

theorem holds24_5 : Block.ok 21 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 2482 812) (Block.part data25_6 0 2880))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 2482 812 (by decide +kernel)) (Block.ok.part holds25_6 0 2880 (by decide +kernel)))

theorem holds24_4 : Block.ok 21 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_4 2155 1139) (Block.part data25_5 0 2482))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 2155 1139 (by decide +kernel)) (Block.ok.part holds25_5 0 2482 (by decide +kernel)))

theorem holds24_3 : Block.ok 21 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 1542 1752) (Block.part data25_4 0 2155))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 1542 1752 (by decide +kernel)) (Block.ok.part holds25_4 0 2155 (by decide +kernel)))

theorem holds24_2 : Block.ok 21 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 1018 2276) (Block.part data25_3 0 1542))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 1018 2276 (by decide +kernel)) (Block.ok.part holds25_3 0 1542 (by decide +kernel)))

theorem holds24_1 : Block.ok 21 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 502 2792) (Block.part data25_2 0 1018))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 502 2792 (by decide +kernel)) (Block.ok.part holds25_2 0 1018 (by decide +kernel)))

theorem holds24_0 : Block.ok 21 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 502))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 502 (by decide +kernel)))

theorem holds23_7 : Block.ok 21 data23_7 :=
  Block.pass (b := (Block.part data24_6 744 2824)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_6 744 2824 (by decide +kernel))
