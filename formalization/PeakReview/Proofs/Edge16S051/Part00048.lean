module

public import PeakReview.Proofs.Edge16S051.Part00041

/-! Terminal root 16. The kernel checks every transition on 168,291 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_24 2818 1149) (Block.part data21_25 0 2653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 2818 1149 (by decide +kernel)) (Block.ok.part holds21_25 0 2653 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_23 2904 1063) (Block.part data21_24 0 2818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 2904 1063 (by decide +kernel)) (Block.ok.part holds21_24 0 2818 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_22 3035 932) (Block.part data21_23 0 2904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3035 932 (by decide +kernel)) (Block.ok.part holds21_23 0 2904 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_21 3356 611) (Block.part data21_22 0 3035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 3356 611 (by decide +kernel)) (Block.ok.part holds21_22 0 3035 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_20 3789 178) (Block.part data21_21 0 3356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 3789 178 (by decide +kernel)) (Block.ok.part holds21_21 0 3356 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.part data21_20 211 3578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_20 211 3578 (by decide +kernel))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_19 401 3566) (Block.part data21_20 0 211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 401 3566 (by decide +kernel)) (Block.ok.part holds21_20 0 211 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_18 680 3287) (Block.part data21_19 0 401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 680 3287 (by decide +kernel)) (Block.ok.part holds21_19 0 401 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_17 967 3000) (Block.part data21_18 0 680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 967 3000 (by decide +kernel)) (Block.ok.part holds21_18 0 680 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_16 1367 2600) (Block.part data21_17 0 967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 1367 2600 (by decide +kernel)) (Block.ok.part holds21_17 0 967 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_15 1732 2235) (Block.part data21_16 0 1367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1732 2235 (by decide +kernel)) (Block.ok.part holds21_16 0 1367 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_14 1961 2005) (Block.part data21_15 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1961 2005 (by decide +kernel)) (Block.ok.part holds21_15 0 1732 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_13 2110 1857) (Block.part data21_14 0 1961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2110 1857 (by decide +kernel)) (Block.ok.part holds21_14 0 1961 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_12 2232 1735) (Block.part data21_13 0 2110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2232 1735 (by decide +kernel)) (Block.ok.part holds21_13 0 2110 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_11 2423 1544) (Block.part data21_12 0 2232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2423 1544 (by decide +kernel)) (Block.ok.part holds21_12 0 2232 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 2551 1416) (Block.part data21_11 0 2423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2551 1416 (by decide +kernel)) (Block.ok.part holds21_11 0 2423 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 2646 1321) (Block.part data21_10 0 2551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2646 1321 (by decide +kernel)) (Block.ok.part holds21_10 0 2551 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 2847 1120) (Block.part data21_9 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2847 1120 (by decide +kernel)) (Block.ok.part holds21_9 0 2646 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 2975 992) (Block.part data21_8 0 2847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2975 992 (by decide +kernel)) (Block.ok.part holds21_8 0 2847 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 3253 714) (Block.part data21_7 0 2975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3253 714 (by decide +kernel)) (Block.ok.part holds21_7 0 2975 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 3500 467) (Block.part data21_6 0 3253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3500 467 (by decide +kernel)) (Block.ok.part holds21_6 0 3253 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 3651 316) (Block.part data21_5 0 3500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3651 316 (by decide +kernel)) (Block.ok.part holds21_5 0 3500 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 3738 229) (Block.part data21_4 0 3651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3738 229 (by decide +kernel)) (Block.ok.part holds21_4 0 3651 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 3847 120) (Block.part data21_3 0 3738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3847 120 (by decide +kernel)) (Block.ok.part holds21_3 0 3738 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.part data21_2 12 3835)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 12 3835 (by decide +kernel))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 70 3897) (Block.part data21_2 0 12))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 70 3897 (by decide +kernel)) (Block.ok.part holds21_2 0 12 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 70))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 70 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.part data20_60 488 3522)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_60 488 3522 (by decide +kernel))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_59 749 3260) (Block.part data20_60 0 488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 749 3260 (by decide +kernel)) (Block.ok.part holds20_60 0 488 (by decide +kernel)))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_58 950 3060) (Block.part data20_59 0 749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 950 3060 (by decide +kernel)) (Block.ok.part holds20_59 0 749 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_57 1031 2978) (Block.part data20_58 0 950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 1031 2978 (by decide +kernel)) (Block.ok.part holds20_58 0 950 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_56 1135 2874) (Block.part data20_57 0 1031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 1135 2874 (by decide +kernel)) (Block.ok.part holds20_57 0 1031 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_55 1131 2879) (Block.part data20_56 0 1135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 1131 2879 (by decide +kernel)) (Block.ok.part holds20_56 0 1135 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_54 1015 2994) (Block.part data20_55 0 1131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 1015 2994 (by decide +kernel)) (Block.ok.part holds20_55 0 1131 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_53 722 3288) (Block.part data20_54 0 1015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 722 3288 (by decide +kernel)) (Block.ok.part holds20_54 0 1015 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_52 606 3403) (Block.part data20_53 0 722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 606 3403 (by decide +kernel)) (Block.ok.part holds20_53 0 722 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_51 433 3576) (Block.part data20_52 0 606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 433 3576 (by decide +kernel)) (Block.ok.part holds20_52 0 606 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_50 195 3815) (Block.part data20_51 0 433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 195 3815 (by decide +kernel)) (Block.ok.part holds20_51 0 433 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_48 3982 28) (Block.add data20_49 (Block.part data20_50 0 195)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 3982 28 (by decide +kernel)) (Block.ok.add holds20_49 (Block.ok.part holds20_50 0 195 (by decide +kernel))))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_47 3722 287) (Block.part data20_48 0 3982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 3722 287 (by decide +kernel)) (Block.ok.part holds20_48 0 3982 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_46 3525 484) (Block.part data20_47 0 3722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 3525 484 (by decide +kernel)) (Block.ok.part holds20_47 0 3722 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_45 3327 683) (Block.part data20_46 0 3525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 3327 683 (by decide +kernel)) (Block.ok.part holds20_46 0 3525 (by decide +kernel)))
