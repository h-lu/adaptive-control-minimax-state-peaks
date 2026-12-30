module

public import PeakReview.Proofs.Edge16S111.Part00041

/-! Terminal root 16. The kernel checks every transition on 166,761 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_10 3251 750) (Block.part data22_11 0 2650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3251 750 (by decide +kernel)) (Block.ok.part holds22_11 0 2650 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 3683 317) (Block.part data22_10 0 3251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 3683 317 (by decide +kernel)) (Block.ok.part holds22_10 0 3251 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 3950 51) (Block.part data22_9 0 3683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3950 51 (by decide +kernel)) (Block.ok.part holds22_9 0 3683 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.part data22_8 193 3757)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 193 3757 (by decide +kernel))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 671 3330) (Block.part data22_8 0 193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 671 3330 (by decide +kernel)) (Block.ok.part holds22_8 0 193 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 1090 2910) (Block.part data22_7 0 671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1090 2910 (by decide +kernel)) (Block.ok.part holds22_7 0 671 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 1428 2573) (Block.part data22_6 0 1090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1428 2573 (by decide +kernel)) (Block.ok.part holds22_6 0 1090 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1907 2093) (Block.part data22_5 0 1428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1907 2093 (by decide +kernel)) (Block.ok.part holds22_5 0 1428 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2466 1535) (Block.part data22_4 0 1907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2466 1535 (by decide +kernel)) (Block.ok.part holds22_4 0 1907 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 3000 1000) (Block.part data22_3 0 2466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3000 1000 (by decide +kernel)) (Block.ok.part holds22_3 0 2466 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3340 661) (Block.part data22_2 0 3000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3340 661 (by decide +kernel)) (Block.ok.part holds22_2 0 3000 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3645 355) (Block.part data22_1 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3645 355 (by decide +kernel)) (Block.ok.part holds22_1 0 3340 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3645)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3645 (by decide +kernel))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.part data21_48 1811 2153)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_48 1811 2153 (by decide +kernel))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_47 3347 617) (Block.part data21_48 0 1811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 3347 617 (by decide +kernel)) (Block.ok.part holds21_48 0 1811 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.part data21_47 677 2670)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_47 677 2670 (by decide +kernel))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_46 1798 2166) (Block.part data21_47 0 677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 1798 2166 (by decide +kernel)) (Block.ok.part holds21_47 0 677 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_45 2817 1147) (Block.part data21_46 0 1798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 2817 1147 (by decide +kernel)) (Block.ok.part holds21_46 0 1798 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_44 3812 151) (Block.part data21_45 0 2817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 3812 151 (by decide +kernel)) (Block.ok.part holds21_45 0 2817 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.part data21_44 874 2938)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_44 874 2938 (by decide +kernel))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_43 1768 2196) (Block.part data21_44 0 874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 1768 2196 (by decide +kernel)) (Block.ok.part holds21_44 0 874 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_42 2558 1406) (Block.part data21_43 0 1768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 2558 1406 (by decide +kernel)) (Block.ok.part holds21_43 0 1768 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_41 3562 402) (Block.part data21_42 0 2558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 3562 402 (by decide +kernel)) (Block.ok.part holds21_42 0 2558 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.part data21_41 387 3175)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_41 387 3175 (by decide +kernel))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_40 1244 2719) (Block.part data21_41 0 387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 1244 2719 (by decide +kernel)) (Block.ok.part holds21_41 0 387 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_39 2160 1804) (Block.part data21_40 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 2160 1804 (by decide +kernel)) (Block.ok.part holds21_40 0 1244 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_38 2883 1081) (Block.part data21_39 0 2160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 2883 1081 (by decide +kernel)) (Block.ok.part holds21_39 0 2160 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_37 3560 404) (Block.part data21_38 0 2883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 3560 404 (by decide +kernel)) (Block.ok.part holds21_38 0 2883 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.part data21_37 367 3193)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_37 367 3193 (by decide +kernel))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_36 1283 2681) (Block.part data21_37 0 367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 1283 2681 (by decide +kernel)) (Block.ok.part holds21_37 0 367 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_35 2382 1581) (Block.part data21_36 0 1283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 2382 1581 (by decide +kernel)) (Block.ok.part holds21_36 0 1283 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_34 3386 578) (Block.part data21_35 0 2382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 3386 578 (by decide +kernel)) (Block.ok.part holds21_35 0 2382 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.part data21_34 562 2824)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_34 562 2824 (by decide +kernel))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_33 1603 2361) (Block.part data21_34 0 562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 1603 2361 (by decide +kernel)) (Block.ok.part holds21_34 0 562 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_32 2591 1373) (Block.part data21_33 0 1603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2591 1373 (by decide +kernel)) (Block.ok.part holds21_33 0 1603 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_31 3395 568) (Block.part data21_32 0 2591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 3395 568 (by decide +kernel)) (Block.ok.part holds21_32 0 2591 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.part data21_31 212 3183)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_31 212 3183 (by decide +kernel))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_30 762 3202) (Block.part data21_31 0 212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 762 3202 (by decide +kernel)) (Block.ok.part holds21_31 0 212 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_29 1333 2631) (Block.part data21_30 0 762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 1333 2631 (by decide +kernel)) (Block.ok.part holds21_30 0 762 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_28 1755 2209) (Block.part data21_29 0 1333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 1755 2209 (by decide +kernel)) (Block.ok.part holds21_29 0 1333 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_27 1842 2122) (Block.part data21_28 0 1755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 1842 2122 (by decide +kernel)) (Block.ok.part holds21_28 0 1755 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_26 1966 1997) (Block.part data21_27 0 1842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 1966 1997 (by decide +kernel)) (Block.ok.part holds21_27 0 1842 (by decide +kernel)))
