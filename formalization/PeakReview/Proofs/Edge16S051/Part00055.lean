module

public import PeakReview.Proofs.Edge16S051.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,106 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_44 3105 904) (Block.part data20_45 0 3327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 3105 904 (by decide +kernel)) (Block.ok.part holds20_45 0 3327 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_43 2892 1118) (Block.part data20_44 0 3105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 2892 1118 (by decide +kernel)) (Block.ok.part holds20_44 0 3105 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_42 2810 1199) (Block.part data20_43 0 2892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 2810 1199 (by decide +kernel)) (Block.ok.part holds20_43 0 2892 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_41 2781 1228) (Block.part data20_42 0 2810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 2781 1228 (by decide +kernel)) (Block.ok.part holds20_42 0 2810 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_40 2649 1361) (Block.part data20_41 0 2781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 2649 1361 (by decide +kernel)) (Block.ok.part holds20_41 0 2781 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_39 2577 1432) (Block.part data20_40 0 2649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 2577 1432 (by decide +kernel)) (Block.ok.part holds20_40 0 2649 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_38 2541 1469) (Block.part data20_39 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 2541 1469 (by decide +kernel)) (Block.ok.part holds20_39 0 2577 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_37 2517 1492) (Block.part data20_38 0 2541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 2517 1492 (by decide +kernel)) (Block.ok.part holds20_38 0 2541 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_36 2355 1654) (Block.part data20_37 0 2517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 2355 1654 (by decide +kernel)) (Block.ok.part holds20_37 0 2517 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_35 2163 1847) (Block.part data20_36 0 2355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 2163 1847 (by decide +kernel)) (Block.ok.part holds20_36 0 2355 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_34 1803 2206) (Block.part data20_35 0 2163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 1803 2206 (by decide +kernel)) (Block.ok.part holds20_35 0 2163 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_33 1749 2261) (Block.part data20_34 0 1803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 1749 2261 (by decide +kernel)) (Block.ok.part holds20_34 0 1803 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_32 1597 2412) (Block.part data20_33 0 1749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 1597 2412 (by decide +kernel)) (Block.ok.part holds20_33 0 1749 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_31 1306 2703) (Block.part data20_32 0 1597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 1306 2703 (by decide +kernel)) (Block.ok.part holds20_32 0 1597 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_30 1038 2972) (Block.part data20_31 0 1306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 1038 2972 (by decide +kernel)) (Block.ok.part holds20_31 0 1306 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_29 677 3332) (Block.part data20_30 0 1038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 677 3332 (by decide +kernel)) (Block.ok.part holds20_30 0 1038 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_28 584 3425) (Block.part data20_29 0 677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 584 3425 (by decide +kernel)) (Block.ok.part holds20_29 0 677 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_27 403 3607) (Block.part data20_28 0 584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 403 3607 (by decide +kernel)) (Block.ok.part holds20_28 0 584 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_26 207 3802) (Block.part data20_27 0 403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 207 3802 (by decide +kernel)) (Block.ok.part holds20_27 0 403 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_24 3924 85) (Block.add data20_25 (Block.part data20_26 0 207)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 3924 85 (by decide +kernel)) (Block.ok.add holds20_25 (Block.ok.part holds20_26 0 207 (by decide +kernel))))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_23 3822 187) (Block.part data20_24 0 3924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3822 187 (by decide +kernel)) (Block.ok.part holds20_24 0 3924 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_22 3702 308) (Block.part data20_23 0 3822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3702 308 (by decide +kernel)) (Block.ok.part holds20_23 0 3822 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_21 3712 297) (Block.part data20_22 0 3702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 3712 297 (by decide +kernel)) (Block.ok.part holds20_22 0 3702 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_20 3612 398) (Block.part data20_21 0 3712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3612 398 (by decide +kernel)) (Block.ok.part holds20_21 0 3712 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_19 3426 583) (Block.part data20_20 0 3612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 3426 583 (by decide +kernel)) (Block.ok.part holds20_20 0 3612 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_18 3315 694) (Block.part data20_19 0 3426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3315 694 (by decide +kernel)) (Block.ok.part holds20_19 0 3426 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_17 3100 910) (Block.part data20_18 0 3315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3100 910 (by decide +kernel)) (Block.ok.part holds20_18 0 3315 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_16 2777 1232) (Block.part data20_17 0 3100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2777 1232 (by decide +kernel)) (Block.ok.part holds20_17 0 3100 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_15 2590 1420) (Block.part data20_16 0 2777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2590 1420 (by decide +kernel)) (Block.ok.part holds20_16 0 2777 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_14 2383 1626) (Block.part data20_15 0 2590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2383 1626 (by decide +kernel)) (Block.ok.part holds20_15 0 2590 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_13 2090 1919) (Block.part data20_14 0 2383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2090 1919 (by decide +kernel)) (Block.ok.part holds20_14 0 2383 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 1870 2140) (Block.part data20_13 0 2090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1870 2140 (by decide +kernel)) (Block.ok.part holds20_13 0 2090 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 1600 2409) (Block.part data20_12 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1600 2409 (by decide +kernel)) (Block.ok.part holds20_12 0 1870 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 1413 2597) (Block.part data20_11 0 1600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1413 2597 (by decide +kernel)) (Block.ok.part holds20_11 0 1600 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 1351 2658) (Block.part data20_10 0 1413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1351 2658 (by decide +kernel)) (Block.ok.part holds20_10 0 1413 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 1189 2820) (Block.part data20_9 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1189 2820 (by decide +kernel)) (Block.ok.part holds20_9 0 1351 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 1203 2807) (Block.part data20_8 0 1189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1203 2807 (by decide +kernel)) (Block.ok.part holds20_8 0 1189 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 1033 2976) (Block.part data20_7 0 1203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1033 2976 (by decide +kernel)) (Block.ok.part holds20_7 0 1203 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1018 2992) (Block.part data20_6 0 1033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1018 2992 (by decide +kernel)) (Block.ok.part holds20_6 0 1033 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 844 3165) (Block.part data20_5 0 1018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 844 3165 (by decide +kernel)) (Block.ok.part holds20_5 0 1018 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 710 3299) (Block.part data20_4 0 844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 710 3299 (by decide +kernel)) (Block.ok.part holds20_4 0 844 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 456 3554) (Block.part data20_3 0 710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 456 3554 (by decide +kernel)) (Block.ok.part holds20_3 0 710 (by decide +kernel)))
