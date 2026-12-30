module

public import PeakReview.Proofs.Edge16S024.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,844 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S024
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3319 602) (Block.part data22_1 0 2740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3319 602 (by decide +kernel)) (Block.ok.part holds22_1 0 2740 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3319)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3319 (by decide +kernel))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.part data21_35 830 3194)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_35 830 3194 (by decide +kernel))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_34 1557 2466) (Block.part data21_35 0 830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 1557 2466 (by decide +kernel)) (Block.ok.part holds21_35 0 830 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_33 2122 1901) (Block.part data21_34 0 1557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 2122 1901 (by decide +kernel)) (Block.ok.part holds21_34 0 1557 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_32 2552 1471) (Block.part data21_33 0 2122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2552 1471 (by decide +kernel)) (Block.ok.part holds21_33 0 2122 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_31 3168 855) (Block.part data21_32 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 3168 855 (by decide +kernel)) (Block.ok.part holds21_32 0 2552 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_30 3767 256) (Block.part data21_31 0 3168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 3767 256 (by decide +kernel)) (Block.ok.part holds21_31 0 3168 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.part data21_30 300 3467)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_30 300 3467 (by decide +kernel))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_29 957 3066) (Block.part data21_30 0 300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 957 3066 (by decide +kernel)) (Block.ok.part holds21_30 0 300 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_28 1532 2491) (Block.part data21_29 0 957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 1532 2491 (by decide +kernel)) (Block.ok.part holds21_29 0 957 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_27 1930 2093) (Block.part data21_28 0 1532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 1930 2093 (by decide +kernel)) (Block.ok.part holds21_28 0 1532 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_26 2211 1812) (Block.part data21_27 0 1930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 2211 1812 (by decide +kernel)) (Block.ok.part holds21_27 0 1930 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_25 2575 1448) (Block.part data21_26 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 2575 1448 (by decide +kernel)) (Block.ok.part holds21_26 0 2211 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_24 2944 1079) (Block.part data21_25 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 2944 1079 (by decide +kernel)) (Block.ok.part holds21_25 0 2575 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_23 3189 834) (Block.part data21_24 0 2944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 3189 834 (by decide +kernel)) (Block.ok.part holds21_24 0 2944 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_22 3223 800) (Block.part data21_23 0 3189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3223 800 (by decide +kernel)) (Block.ok.part holds21_23 0 3189 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_21 3225 798) (Block.part data21_22 0 3223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 3225 798 (by decide +kernel)) (Block.ok.part holds21_22 0 3223 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_20 3118 905) (Block.part data21_21 0 3225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 3118 905 (by decide +kernel)) (Block.ok.part holds21_21 0 3225 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_19 3348 675) (Block.part data21_20 0 3118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 3348 675 (by decide +kernel)) (Block.ok.part holds21_20 0 3118 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_18 3714 309) (Block.part data21_19 0 3348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 3714 309 (by decide +kernel)) (Block.ok.part holds21_19 0 3348 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.part data21_18 111 3603)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_18 111 3603 (by decide +kernel))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_17 362 3662) (Block.part data21_18 0 111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 362 3662 (by decide +kernel)) (Block.ok.part holds21_18 0 111 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_16 508 3515) (Block.part data21_17 0 362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 508 3515 (by decide +kernel)) (Block.ok.part holds21_17 0 362 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_15 655 3368) (Block.part data21_16 0 508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 655 3368 (by decide +kernel)) (Block.ok.part holds21_16 0 508 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_14 788 3235) (Block.part data21_15 0 655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 788 3235 (by decide +kernel)) (Block.ok.part holds21_15 0 655 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_13 982 3041) (Block.part data21_14 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 982 3041 (by decide +kernel)) (Block.ok.part holds21_14 0 788 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_12 1294 2729) (Block.part data21_13 0 982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1294 2729 (by decide +kernel)) (Block.ok.part holds21_13 0 982 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_11 1574 2449) (Block.part data21_12 0 1294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1574 2449 (by decide +kernel)) (Block.ok.part holds21_12 0 1294 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 1909 2114) (Block.part data21_11 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 1909 2114 (by decide +kernel)) (Block.ok.part holds21_11 0 1574 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 2125 1898) (Block.part data21_10 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2125 1898 (by decide +kernel)) (Block.ok.part holds21_10 0 1909 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 2386 1637) (Block.part data21_9 0 2125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2386 1637 (by decide +kernel)) (Block.ok.part holds21_9 0 2125 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 2533 1490) (Block.part data21_8 0 2386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2533 1490 (by decide +kernel)) (Block.ok.part holds21_8 0 2386 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 2769 1254) (Block.part data21_7 0 2533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2769 1254 (by decide +kernel)) (Block.ok.part holds21_7 0 2533 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 3065 958) (Block.part data21_6 0 2769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3065 958 (by decide +kernel)) (Block.ok.part holds21_6 0 2769 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 3396 627) (Block.part data21_5 0 3065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3396 627 (by decide +kernel)) (Block.ok.part holds21_5 0 3065 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 3601 422) (Block.part data21_4 0 3396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3601 422 (by decide +kernel)) (Block.ok.part holds21_4 0 3396 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 3791 232) (Block.part data21_3 0 3601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3791 232 (by decide +kernel)) (Block.ok.part holds21_3 0 3601 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3891 132) (Block.part data21_2 0 3791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3891 132 (by decide +kernel)) (Block.ok.part holds21_2 0 3791 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3999 24) (Block.part data21_1 0 3891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3999 24 (by decide +kernel)) (Block.ok.part holds21_1 0 3891 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3999)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3999 (by decide +kernel))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.part data20_38 301 3669)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_38 301 3669 (by decide +kernel))
