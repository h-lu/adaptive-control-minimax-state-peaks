module

public import PeakReview.Proofs.Edge16S043.Part00027

/-! Terminal root 16. The kernel checks every transition on 163,532 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S043
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 422 3555) (Block.part data19_5 0 540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 422 3555 (by decide +kernel)) (Block.ok.part holds19_5 0 540 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 339 3639) (Block.part data19_4 0 422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 339 3639 (by decide +kernel)) (Block.ok.part holds19_4 0 422 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 206 3771) (Block.part data19_3 0 339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 206 3771 (by decide +kernel)) (Block.ok.part holds19_3 0 339 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 121 3857) (Block.part data19_2 0 206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 121 3857 (by decide +kernel)) (Block.ok.part holds19_2 0 206 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 121 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_19 3565 327) data18_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3565 327 (by decide +kernel)) holds18_20)

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_18 3054 838) (Block.part data18_19 0 3565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3054 838 (by decide +kernel)) (Block.ok.part holds18_19 0 3565 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_17 2382 1510) (Block.part data18_18 0 3054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2382 1510 (by decide +kernel)) (Block.ok.part holds18_18 0 3054 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_16 1752 2140) (Block.part data18_17 0 2382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1752 2140 (by decide +kernel)) (Block.ok.part holds18_17 0 2382 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_15 1092 2800) (Block.part data18_16 0 1752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1092 2800 (by decide +kernel)) (Block.ok.part holds18_16 0 1752 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_14 531 3361) (Block.part data18_15 0 1092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 531 3361 (by decide +kernel)) (Block.ok.part holds18_15 0 1092 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_12 3766 126) (Block.add data18_13 (Block.part data18_14 0 531)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3766 126 (by decide +kernel)) (Block.ok.add holds18_13 (Block.ok.part holds18_14 0 531 (by decide +kernel))))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 3226 666) (Block.part data18_12 0 3766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3226 666 (by decide +kernel)) (Block.ok.part holds18_12 0 3766 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 2790 1103) (Block.part data18_11 0 3226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2790 1103 (by decide +kernel)) (Block.ok.part holds18_11 0 3226 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 2255 1637) (Block.part data18_10 0 2790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2255 1637 (by decide +kernel)) (Block.ok.part holds18_10 0 2790 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 1872 2020) (Block.part data18_9 0 2255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 1872 2020 (by decide +kernel)) (Block.ok.part holds18_9 0 2255 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 1565 2327) (Block.part data18_8 0 1872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1565 2327 (by decide +kernel)) (Block.ok.part holds18_8 0 1872 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 1480 2412) (Block.part data18_7 0 1565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1480 2412 (by decide +kernel)) (Block.ok.part holds18_7 0 1565 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 1223 2669) (Block.part data18_6 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1223 2669 (by decide +kernel)) (Block.ok.part holds18_6 0 1480 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 1019 2873) (Block.part data18_5 0 1223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1019 2873 (by decide +kernel)) (Block.ok.part holds18_5 0 1223 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 685 3207) (Block.part data18_4 0 1019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 685 3207 (by decide +kernel)) (Block.ok.part holds18_4 0 1019 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 410 3482) (Block.part data18_3 0 685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 410 3482 (by decide +kernel)) (Block.ok.part holds18_3 0 685 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 255 3637) (Block.part data18_2 0 410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 255 3637 (by decide +kernel)) (Block.ok.part holds18_2 0 410 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 255 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_17 3215 688) data17_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3215 688 (by decide +kernel)) holds17_18)

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_16 2357 1547) (Block.part data17_17 0 3215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2357 1547 (by decide +kernel)) (Block.ok.part holds17_17 0 3215 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 1472 2431) (Block.part data17_16 0 2357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1472 2431 (by decide +kernel)) (Block.ok.part holds17_16 0 2357 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 445 3459) (Block.part data17_15 0 1472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 445 3459 (by decide +kernel)) (Block.ok.part holds17_15 0 1472 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 3370 533) (Block.add data17_13 (Block.part data17_14 0 445)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3370 533 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 445 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 2509 1395) (Block.part data17_12 0 3370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2509 1395 (by decide +kernel)) (Block.ok.part holds17_12 0 3370 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 1703 2200) (Block.part data17_11 0 2509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1703 2200 (by decide +kernel)) (Block.ok.part holds17_11 0 2509 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 819 3085) (Block.part data17_10 0 1703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 819 3085 (by decide +kernel)) (Block.ok.part holds17_10 0 1703 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 3896 8) (Block.add data17_8 (Block.part data17_9 0 819)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3896 8 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 819 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 3314 589) (Block.part data17_7 0 3896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3314 589 (by decide +kernel)) (Block.ok.part holds17_7 0 3896 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 2726 1177) (Block.part data17_6 0 3314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2726 1177 (by decide +kernel)) (Block.ok.part holds17_6 0 3314 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 2160 1744) (Block.part data17_5 0 2726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2160 1744 (by decide +kernel)) (Block.ok.part holds17_5 0 2726 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 1522 2381) (Block.part data17_4 0 2160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1522 2381 (by decide +kernel)) (Block.ok.part holds17_4 0 2160 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 927 2977) (Block.part data17_3 0 1522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 927 2977 (by decide +kernel)) (Block.ok.part holds17_3 0 1522 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 505 3398) (Block.part data17_2 0 927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 505 3398 (by decide +kernel)) (Block.ok.part holds17_2 0 927 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 505 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_14 3022 854) data16_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3022 854 (by decide +kernel)) holds16_15)

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_13 1921 1955) (Block.part data16_14 0 3022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 1921 1955 (by decide +kernel)) (Block.ok.part holds16_14 0 3022 (by decide +kernel)))
