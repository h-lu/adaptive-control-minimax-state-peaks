module

public import PeakReview.Proofs.Press8.Part00043

/-! Terminal root 8. The kernel checks every transition on 146,845 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds41_61 : Block.ok 8 data41_61 :=
  Block.pass (b := (Block.part data42_44 176 2668)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_44 176 2668 (by decide +kernel))

theorem holds41_60 : Block.ok 8 data41_60 :=
  Block.pass (b := (Block.add (Block.part data42_43 1627 2467) (Block.part data42_44 0 176))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_43 1627 2467 (by decide +kernel)) (Block.ok.part holds42_44 0 176 (by decide +kernel)))

theorem holds41_59 : Block.ok 8 data41_59 :=
  Block.pass (b := (Block.add (Block.part data42_42 2845 1248) (Block.part data42_43 0 1627))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_42 2845 1248 (by decide +kernel)) (Block.ok.part holds42_43 0 1627 (by decide +kernel)))

theorem holds41_58 : Block.ok 8 data41_58 :=
  Block.pass (b := (Block.add (Block.part data42_41 3916 177) (Block.part data42_42 0 2845))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_41 3916 177 (by decide +kernel)) (Block.ok.part holds42_42 0 2845 (by decide +kernel)))

theorem holds41_57 : Block.ok 8 data41_57 :=
  Block.pass (b := (Block.part data42_41 785 3131)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_41 785 3131 (by decide +kernel))

theorem holds41_56 : Block.ok 8 data41_56 :=
  Block.pass (b := (Block.add (Block.part data42_40 1598 2495) (Block.part data42_41 0 785))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_40 1598 2495 (by decide +kernel)) (Block.ok.part holds42_41 0 785 (by decide +kernel)))

theorem holds41_55 : Block.ok 8 data41_55 :=
  Block.pass (b := (Block.add (Block.part data42_39 2378 1715) (Block.part data42_40 0 1598))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_39 2378 1715 (by decide +kernel)) (Block.ok.part holds42_40 0 1598 (by decide +kernel)))

theorem holds41_54 : Block.ok 8 data41_54 :=
  Block.pass (b := (Block.add (Block.part data42_38 3249 845) (Block.part data42_39 0 2378))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_38 3249 845 (by decide +kernel)) (Block.ok.part holds42_39 0 2378 (by decide +kernel)))

theorem holds41_53 : Block.ok 8 data41_53 :=
  Block.pass (b := (Block.part data42_38 36 3213)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_38 36 3213 (by decide +kernel))

theorem holds41_52 : Block.ok 8 data41_52 :=
  Block.pass (b := (Block.add (Block.part data42_37 840 3253) (Block.part data42_38 0 36))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_37 840 3253 (by decide +kernel)) (Block.ok.part holds42_38 0 36 (by decide +kernel)))

theorem holds41_51 : Block.ok 8 data41_51 :=
  Block.pass (b := (Block.add (Block.part data42_36 1741 2352) (Block.part data42_37 0 840))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_36 1741 2352 (by decide +kernel)) (Block.ok.part holds42_37 0 840 (by decide +kernel)))

theorem holds41_50 : Block.ok 8 data41_50 :=
  Block.pass (b := (Block.add (Block.part data42_35 2816 1277) (Block.part data42_36 0 1741))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_35 2816 1277 (by decide +kernel)) (Block.ok.part holds42_36 0 1741 (by decide +kernel)))

theorem holds41_49 : Block.ok 8 data41_49 :=
  Block.pass (b := (Block.add (Block.part data42_34 3882 211) (Block.part data42_35 0 2816))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_34 3882 211 (by decide +kernel)) (Block.ok.part holds42_35 0 2816 (by decide +kernel)))

theorem holds41_48 : Block.ok 8 data41_48 :=
  Block.pass (b := (Block.part data42_34 614 3268)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_34 614 3268 (by decide +kernel))

theorem holds41_47 : Block.ok 8 data41_47 :=
  Block.pass (b := (Block.add (Block.part data42_33 1413 2680) (Block.part data42_34 0 614))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_33 1413 2680 (by decide +kernel)) (Block.ok.part holds42_34 0 614 (by decide +kernel)))

theorem holds41_46 : Block.ok 8 data41_46 :=
  Block.pass (b := (Block.add (Block.part data42_32 2437 1657) (Block.part data42_33 0 1413))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_32 2437 1657 (by decide +kernel)) (Block.ok.part holds42_33 0 1413 (by decide +kernel)))

theorem holds41_45 : Block.ok 8 data41_45 :=
  Block.pass (b := (Block.add (Block.part data42_31 3325 768) (Block.part data42_32 0 2437))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_31 3325 768 (by decide +kernel)) (Block.ok.part holds42_32 0 2437 (by decide +kernel)))

theorem holds41_44 : Block.ok 8 data41_44 :=
  Block.pass (b := (Block.part data42_31 102 3223)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_31 102 3223 (by decide +kernel))

theorem holds41_43 : Block.ok 8 data41_43 :=
  Block.pass (b := (Block.add (Block.part data42_30 1107 2986) (Block.part data42_31 0 102))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_30 1107 2986 (by decide +kernel)) (Block.ok.part holds42_31 0 102 (by decide +kernel)))

theorem holds41_42 : Block.ok 8 data41_42 :=
  Block.pass (b := (Block.add (Block.part data42_29 2173 1920) (Block.part data42_30 0 1107))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_29 2173 1920 (by decide +kernel)) (Block.ok.part holds42_30 0 1107 (by decide +kernel)))

theorem holds41_41 : Block.ok 8 data41_41 :=
  Block.pass (b := (Block.add (Block.part data42_28 2792 1301) (Block.part data42_29 0 2173))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_28 2792 1301 (by decide +kernel)) (Block.ok.part holds42_29 0 2173 (by decide +kernel)))

theorem holds41_40 : Block.ok 8 data41_40 :=
  Block.pass (b := (Block.add (Block.part data42_27 3230 864) (Block.part data42_28 0 2792))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_27 3230 864 (by decide +kernel)) (Block.ok.part holds42_28 0 2792 (by decide +kernel)))

theorem holds41_39 : Block.ok 8 data41_39 :=
  Block.pass (b := (Block.add (Block.part data42_26 3496 597) (Block.part data42_27 0 3230))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_26 3496 597 (by decide +kernel)) (Block.ok.part holds42_27 0 3230 (by decide +kernel)))

theorem holds41_38 : Block.ok 8 data41_38 :=
  Block.pass (b := (Block.add (Block.part data42_25 3630 463) (Block.part data42_26 0 3496))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_25 3630 463 (by decide +kernel)) (Block.ok.part holds42_26 0 3496 (by decide +kernel)))

theorem holds41_37 : Block.ok 8 data41_37 :=
  Block.pass (b := (Block.add (Block.part data42_24 3930 163) (Block.part data42_25 0 3630))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_24 3930 163 (by decide +kernel)) (Block.ok.part holds42_25 0 3630 (by decide +kernel)))

theorem holds41_36 : Block.ok 8 data41_36 :=
  Block.pass (b := (Block.part data42_24 128 3802)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_24 128 3802 (by decide +kernel))

theorem holds41_35 : Block.ok 8 data41_35 :=
  Block.pass (b := (Block.add (Block.part data42_23 575 3518) (Block.part data42_24 0 128))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_23 575 3518 (by decide +kernel)) (Block.ok.part holds42_24 0 128 (by decide +kernel)))

theorem holds41_34 : Block.ok 8 data41_34 :=
  Block.pass (b := (Block.add (Block.part data42_22 1272 2821) (Block.part data42_23 0 575))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_22 1272 2821 (by decide +kernel)) (Block.ok.part holds42_23 0 575 (by decide +kernel)))

theorem holds41_33 : Block.ok 8 data41_33 :=
  Block.pass (b := (Block.add (Block.part data42_21 2672 1422) (Block.part data42_22 0 1272))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_21 2672 1422 (by decide +kernel)) (Block.ok.part holds42_22 0 1272 (by decide +kernel)))

theorem holds41_32 : Block.ok 8 data41_32 :=
  Block.pass (b := (Block.part data42_21 4 2668)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_21 4 2668 (by decide +kernel))

theorem holds41_31 : Block.ok 8 data41_31 :=
  Block.pass (b := (Block.add (Block.part data42_20 1229 2864) (Block.part data42_21 0 4))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_20 1229 2864 (by decide +kernel)) (Block.ok.part holds42_21 0 4 (by decide +kernel)))

theorem holds41_30 : Block.ok 8 data41_30 :=
  Block.pass (b := (Block.add (Block.part data42_19 2393 1700) (Block.part data42_20 0 1229))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_19 2393 1700 (by decide +kernel)) (Block.ok.part holds42_20 0 1229 (by decide +kernel)))

theorem holds41_29 : Block.ok 8 data41_29 :=
  Block.pass (b := (Block.add (Block.part data42_18 3245 848) (Block.part data42_19 0 2393))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_18 3245 848 (by decide +kernel)) (Block.ok.part holds42_19 0 2393 (by decide +kernel)))

theorem holds41_28 : Block.ok 8 data41_28 :=
  Block.pass (b := (Block.part data42_18 222 3023)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_18 222 3023 (by decide +kernel))

theorem holds41_27 : Block.ok 8 data41_27 :=
  Block.pass (b := (Block.add (Block.part data42_17 1197 2896) (Block.part data42_18 0 222))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_17 1197 2896 (by decide +kernel)) (Block.ok.part holds42_18 0 222 (by decide +kernel)))

theorem holds41_26 : Block.ok 8 data41_26 :=
  Block.pass (b := (Block.add (Block.part data42_16 2552 1542) (Block.part data42_17 0 1197))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_16 2552 1542 (by decide +kernel)) (Block.ok.part holds42_17 0 1197 (by decide +kernel)))
