module

public import PeakReview.Proofs.Edge16S105.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,734 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_8 275 3752) (Block.part data24_9 0 413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 275 3752 (by decide +kernel)) (Block.ok.part holds24_9 0 413 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 22 4005) (Block.part data24_8 0 275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 22 4005 (by decide +kernel)) (Block.ok.part holds24_8 0 275 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 3876 151) (Block.add data24_6 (Block.part data24_7 0 22)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 3876 151 (by decide +kernel)) (Block.ok.add holds24_6 (Block.ok.part holds24_7 0 22 (by decide +kernel))))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 3937 90) (Block.part data24_5 0 3876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 3937 90 (by decide +kernel)) (Block.ok.part holds24_5 0 3876 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.part data24_4 305 3632)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 305 3632 (by decide +kernel))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 412 3616) (Block.part data24_4 0 305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 412 3616 (by decide +kernel)) (Block.ok.part holds24_4 0 305 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 415 3612) (Block.part data24_3 0 412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 415 3612 (by decide +kernel)) (Block.ok.part holds24_3 0 412 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 286 3741) (Block.part data24_2 0 415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 286 3741 (by decide +kernel)) (Block.ok.part holds24_2 0 415 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 286 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.part data23_30 1011 2927)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_30 1011 2927 (by decide +kernel))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_29 1966 1971) (Block.part data23_30 0 1011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 1966 1971 (by decide +kernel)) (Block.ok.part holds23_30 0 1011 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_28 2882 1055) (Block.part data23_29 0 1966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 2882 1055 (by decide +kernel)) (Block.ok.part holds23_29 0 1966 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_27 3571 367) (Block.part data23_28 0 2882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 3571 367 (by decide +kernel)) (Block.ok.part holds23_28 0 2882 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.part data23_27 193 3378)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_27 193 3378 (by decide +kernel))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_26 456 3481) (Block.part data23_27 0 193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 456 3481 (by decide +kernel)) (Block.ok.part holds23_27 0 193 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_25 945 2992) (Block.part data23_26 0 456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 945 2992 (by decide +kernel)) (Block.ok.part holds23_26 0 456 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_24 1582 2356) (Block.part data23_25 0 945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 1582 2356 (by decide +kernel)) (Block.ok.part holds23_25 0 945 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_23 2197 1740) (Block.part data23_24 0 1582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 2197 1740 (by decide +kernel)) (Block.ok.part holds23_24 0 1582 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_22 2921 1016) (Block.part data23_23 0 2197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 2921 1016 (by decide +kernel)) (Block.ok.part holds23_23 0 2197 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_21 3714 223) (Block.part data23_22 0 2921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 3714 223 (by decide +kernel)) (Block.ok.part holds23_22 0 2921 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.part data23_21 353 3361)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_21 353 3361 (by decide +kernel))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_20 1251 2687) (Block.part data23_21 0 353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 1251 2687 (by decide +kernel)) (Block.ok.part holds23_21 0 353 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_19 2228 1709) (Block.part data23_20 0 1251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2228 1709 (by decide +kernel)) (Block.ok.part holds23_20 0 1251 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_18 3226 711) (Block.part data23_19 0 2228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 3226 711 (by decide +kernel)) (Block.ok.part holds23_19 0 2228 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_17 3825 113) (Block.part data23_18 0 3226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 3825 113 (by decide +kernel)) (Block.ok.part holds23_18 0 3226 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.part data23_17 699 3126)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_17 699 3126 (by decide +kernel))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_16 1397 2540) (Block.part data23_17 0 699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 1397 2540 (by decide +kernel)) (Block.ok.part holds23_17 0 699 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_15 1847 2090) (Block.part data23_16 0 1397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 1847 2090 (by decide +kernel)) (Block.ok.part holds23_16 0 1397 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_14 2261 1676) (Block.part data23_15 0 1847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 2261 1676 (by decide +kernel)) (Block.ok.part holds23_15 0 1847 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_13 2938 1000) (Block.part data23_14 0 2261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 2938 1000 (by decide +kernel)) (Block.ok.part holds23_14 0 2261 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_12 3635 302) (Block.part data23_13 0 2938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 3635 302 (by decide +kernel)) (Block.ok.part holds23_13 0 2938 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.part data23_12 255 3380)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_12 255 3380 (by decide +kernel))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_11 771 3166) (Block.part data23_12 0 255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 771 3166 (by decide +kernel)) (Block.ok.part holds23_12 0 255 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_10 973 2965) (Block.part data23_11 0 771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 973 2965 (by decide +kernel)) (Block.ok.part holds23_11 0 771 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 1102 2835) (Block.part data23_10 0 973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1102 2835 (by decide +kernel)) (Block.ok.part holds23_10 0 973 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 1350 2587) (Block.part data23_9 0 1102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1350 2587 (by decide +kernel)) (Block.ok.part holds23_9 0 1102 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 1627 2310) (Block.part data23_8 0 1350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1627 2310 (by decide +kernel)) (Block.ok.part holds23_8 0 1350 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 1853 2085) (Block.part data23_7 0 1627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1853 2085 (by decide +kernel)) (Block.ok.part holds23_7 0 1627 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 2102 1835) (Block.part data23_6 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2102 1835 (by decide +kernel)) (Block.ok.part holds23_6 0 1853 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 2548 1389) (Block.part data23_5 0 2102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2548 1389 (by decide +kernel)) (Block.ok.part holds23_5 0 2102 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 3041 897) (Block.part data23_4 0 2548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3041 897 (by decide +kernel)) (Block.ok.part holds23_4 0 2548 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 3511 426) (Block.part data23_3 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3511 426 (by decide +kernel)) (Block.ok.part holds23_3 0 3041 (by decide +kernel)))
