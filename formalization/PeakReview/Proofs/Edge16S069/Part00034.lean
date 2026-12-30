module

public import PeakReview.Proofs.Edge16S069.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,192 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_12 3784 217) (Block.part data21_13 0 2675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3784 217 (by decide +kernel)) (Block.ok.part holds21_13 0 2675 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.part data21_12 717 3067)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 717 3067 (by decide +kernel))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_11 1658 2342) (Block.part data21_12 0 717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1658 2342 (by decide +kernel)) (Block.ok.part holds21_12 0 717 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_10 2575 1426) (Block.part data21_11 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2575 1426 (by decide +kernel)) (Block.ok.part holds21_11 0 1658 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 3580 421) (Block.part data21_10 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3580 421 (by decide +kernel)) (Block.ok.part holds21_10 0 2575 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.part data21_9 431 3149)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 431 3149 (by decide +kernel))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 1307 2693) (Block.part data21_9 0 431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1307 2693 (by decide +kernel)) (Block.ok.part holds21_9 0 431 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 2335 1666) (Block.part data21_8 0 1307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2335 1666 (by decide +kernel)) (Block.ok.part holds21_8 0 1307 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_6 3284 717) (Block.part data21_7 0 2335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3284 717 (by decide +kernel)) (Block.ok.part holds21_7 0 2335 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.part data21_6 172 3112)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 172 3112 (by decide +kernel))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 1263 2737) (Block.part data21_6 0 172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1263 2737 (by decide +kernel)) (Block.ok.part holds21_6 0 172 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 2367 1634) (Block.part data21_5 0 1263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2367 1634 (by decide +kernel)) (Block.ok.part holds21_5 0 1263 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 3386 615) (Block.part data21_4 0 2367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3386 615 (by decide +kernel)) (Block.ok.part holds21_4 0 2367 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_3 282 3104)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 282 3104 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1242 2758) (Block.part data21_3 0 282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1242 2758 (by decide +kernel)) (Block.ok.part holds21_3 0 282 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2291 1710) (Block.part data21_2 0 1242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2291 1710 (by decide +kernel)) (Block.ok.part holds21_2 0 1242 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3297 703) (Block.part data21_1 0 2291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3297 703 (by decide +kernel)) (Block.ok.part holds21_1 0 2291 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3297)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3297 (by decide +kernel))

theorem holds19_69 : Block.ok 16 data19_69 :=
  Block.pass (b := (Block.part data20_68 320 3654)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_68 320 3654 (by decide +kernel))

theorem holds19_68 : Block.ok 16 data19_68 :=
  Block.pass (b := (Block.add (Block.part data20_67 560 3414) (Block.part data20_68 0 320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_67 560 3414 (by decide +kernel)) (Block.ok.part holds20_68 0 320 (by decide +kernel)))

theorem holds19_67 : Block.ok 16 data19_67 :=
  Block.pass (b := (Block.add (Block.part data20_66 738 3235) (Block.part data20_67 0 560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_66 738 3235 (by decide +kernel)) (Block.ok.part holds20_67 0 560 (by decide +kernel)))

theorem holds19_66 : Block.ok 16 data19_66 :=
  Block.pass (b := (Block.add (Block.part data20_65 725 3249) (Block.part data20_66 0 738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_65 725 3249 (by decide +kernel)) (Block.ok.part holds20_66 0 738 (by decide +kernel)))

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part data20_64 706 3267) (Block.part data20_65 0 725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_64 706 3267 (by decide +kernel)) (Block.ok.part holds20_65 0 725 (by decide +kernel)))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part data20_63 786 3188) (Block.part data20_64 0 706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_63 786 3188 (by decide +kernel)) (Block.ok.part holds20_64 0 706 (by decide +kernel)))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part data20_62 887 3087) (Block.part data20_63 0 786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_62 887 3087 (by decide +kernel)) (Block.ok.part holds20_63 0 786 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part data20_61 865 3108) (Block.part data20_62 0 887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_61 865 3108 (by decide +kernel)) (Block.ok.part holds20_62 0 887 (by decide +kernel)))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_60 847 3127) (Block.part data20_61 0 865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_60 847 3127 (by decide +kernel)) (Block.ok.part holds20_61 0 865 (by decide +kernel)))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_59 793 3180) (Block.part data20_60 0 847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 793 3180 (by decide +kernel)) (Block.ok.part holds20_60 0 847 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_58 712 3262) (Block.part data20_59 0 793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 712 3262 (by decide +kernel)) (Block.ok.part holds20_59 0 793 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_57 853 3120) (Block.part data20_58 0 712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 853 3120 (by decide +kernel)) (Block.ok.part holds20_58 0 712 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_56 913 3061) (Block.part data20_57 0 853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 913 3061 (by decide +kernel)) (Block.ok.part holds20_57 0 853 (by decide +kernel)))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_55 746 3228) (Block.part data20_56 0 913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 746 3228 (by decide +kernel)) (Block.ok.part holds20_56 0 913 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_54 498 3475) (Block.part data20_55 0 746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 498 3475 (by decide +kernel)) (Block.ok.part holds20_55 0 746 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_53 311 3663) (Block.part data20_54 0 498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 311 3663 (by decide +kernel)) (Block.ok.part holds20_54 0 498 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_52 94 3879) (Block.part data20_53 0 311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 94 3879 (by decide +kernel)) (Block.ok.part holds20_53 0 311 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_51 16 3958) (Block.part data20_52 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 16 3958 (by decide +kernel)) (Block.ok.part holds20_52 0 94 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_49 3894 79) (Block.add data20_50 (Block.part data20_51 0 16)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 3894 79 (by decide +kernel)) (Block.ok.add holds20_50 (Block.ok.part holds20_51 0 16 (by decide +kernel))))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_48 3636 338) (Block.part data20_49 0 3894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 3636 338 (by decide +kernel)) (Block.ok.part holds20_49 0 3894 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_47 3447 526) (Block.part data20_48 0 3636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 3447 526 (by decide +kernel)) (Block.ok.part holds20_48 0 3636 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_46 3340 634) (Block.part data20_47 0 3447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 3340 634 (by decide +kernel)) (Block.ok.part holds20_47 0 3447 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_45 3179 794) (Block.part data20_46 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 3179 794 (by decide +kernel)) (Block.ok.part holds20_46 0 3340 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_44 3009 965) (Block.part data20_45 0 3179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 3009 965 (by decide +kernel)) (Block.ok.part holds20_45 0 3179 (by decide +kernel)))
