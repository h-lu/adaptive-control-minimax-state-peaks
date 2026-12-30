module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S025.Data

/-! Terminal root 16. The kernel checks every transition on 160,062 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S025
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds28_2 : Block.ok 16 data28_2 :=
  Block.pass (b := (Block.part data29_0 903 1178)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 903 1178 (by decide +kernel))

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.part data29_0 236 667)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 236 667 (by decide +kernel))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 236)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 236 (by decide +kernel))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.part data28_2 930 2333)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_2 930 2333 (by decide +kernel))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_1 1854 1409) (Block.part data28_2 0 930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 1854 1409 (by decide +kernel)) (Block.ok.part holds28_2 0 930 (by decide +kernel)))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_0 3165 98) (Block.part data28_1 0 1854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 3165 98 (by decide +kernel)) (Block.ok.part holds28_1 0 1854 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 1447 1718)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 1447 1718 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 1447)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 1447 (by decide +kernel))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.part data27_4 1228 2789)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_4 1228 2789 (by decide +kernel))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_3 2217 1799) (Block.part data27_4 0 1228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 2217 1799 (by decide +kernel)) (Block.ok.part holds27_4 0 1228 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_2 3013 1004) (Block.part data27_3 0 2217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 3013 1004 (by decide +kernel)) (Block.ok.part holds27_3 0 2217 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.part data27_2 174 2839)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 174 2839 (by decide +kernel))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_1 1750 2266) (Block.part data27_2 0 174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 1750 2266 (by decide +kernel)) (Block.ok.part holds27_2 0 174 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_0 3744 272) (Block.part data27_1 0 1750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3744 272 (by decide +kernel)) (Block.ok.part holds27_1 0 1750 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part data27_0 1876 1868)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1876 1868 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1876)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1876 (by decide +kernel))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.part data26_7 549 3323)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_7 549 3323 (by decide +kernel))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_6 577 3294) (Block.part data26_7 0 549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 577 3294 (by decide +kernel)) (Block.ok.part holds26_7 0 549 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_5 470 3401) (Block.part data26_6 0 577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 470 3401 (by decide +kernel)) (Block.ok.part holds26_6 0 577 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_4 619 3252) (Block.part data26_5 0 470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 619 3252 (by decide +kernel)) (Block.ok.part holds26_5 0 470 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_3 1138 2733) (Block.part data26_4 0 619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 1138 2733 (by decide +kernel)) (Block.ok.part holds26_4 0 619 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_2 1874 1997) (Block.part data26_3 0 1138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 1874 1997 (by decide +kernel)) (Block.ok.part holds26_3 0 1138 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 2431 1440) (Block.part data26_2 0 1874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 2431 1440 (by decide +kernel)) (Block.ok.part holds26_2 0 1874 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2925 946) (Block.part data26_1 0 2431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2925 946 (by decide +kernel)) (Block.ok.part holds26_1 0 2431 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2925)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2925 (by decide +kernel))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.part data25_8 615 3069)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_8 615 3069 (by decide +kernel))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_7 824 2860) (Block.part data25_8 0 615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 824 2860 (by decide +kernel)) (Block.ok.part holds25_8 0 615 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_6 810 2874) (Block.part data25_7 0 824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 810 2874 (by decide +kernel)) (Block.ok.part holds25_7 0 824 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 612 3072) (Block.part data25_6 0 810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 612 3072 (by decide +kernel)) (Block.ok.part holds25_6 0 810 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_4 482 3202) (Block.part data25_5 0 612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 482 3202 (by decide +kernel)) (Block.ok.part holds25_5 0 612 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 328 3356) (Block.part data25_4 0 482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 328 3356 (by decide +kernel)) (Block.ok.part holds25_4 0 482 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 3408 276) (Block.add data25_2 (Block.part data25_3 0 328)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 3408 276 (by decide +kernel)) (Block.ok.add holds25_2 (Block.ok.part holds25_3 0 328 (by decide +kernel))))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 3212 472) (Block.part data25_1 0 3408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3212 472 (by decide +kernel)) (Block.ok.part holds25_1 0 3408 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 3212)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 3212 (by decide +kernel))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.part data24_8 632 3099)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_8 632 3099 (by decide +kernel))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_7 932 2799) (Block.part data24_8 0 632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 932 2799 (by decide +kernel)) (Block.ok.part holds24_8 0 632 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_6 1319 2412) (Block.part data24_7 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1319 2412 (by decide +kernel)) (Block.ok.part holds24_7 0 932 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 1604 2127) (Block.part data24_6 0 1319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1604 2127 (by decide +kernel)) (Block.ok.part holds24_6 0 1319 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 1809 1921) (Block.part data24_5 0 1604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1809 1921 (by decide +kernel)) (Block.ok.part holds24_5 0 1604 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 1918 1813) (Block.part data24_4 0 1809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1918 1813 (by decide +kernel)) (Block.ok.part holds24_4 0 1809 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 2283 1448) (Block.part data24_3 0 1918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2283 1448 (by decide +kernel)) (Block.ok.part holds24_3 0 1918 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 2624 1107) (Block.part data24_2 0 2283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2624 1107 (by decide +kernel)) (Block.ok.part holds24_2 0 2283 (by decide +kernel)))
