module

public import PeakReview.Proofs.Edge20S016S000.Part00010
public import PeakReview.Proofs.Edge20S016S001.Part00016
public import PeakReview.Proofs.Edge20S016S002.Part00014
public import PeakReview.Proofs.Edge20S016S003.Part00005
public import PeakReview.Proofs.Edge20S016S004.Part00005
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S016.Data

/-! Terminal root 20. The kernel checks every transition on 166,908 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds19_65 : Block.ok 20 data19_65 :=
  Block.pass (b := (Block.part Edge20S016S004.data0_10 1793 2126)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S016S004.holds0_10 1793 2126 (by decide +kernel))

theorem holds19_64 : Block.ok 20 data19_64 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S004.data0_9 3255 664) (Block.part Edge20S016S004.data0_10 0 1793))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S004.holds0_9 3255 664 (by decide +kernel)) (Block.ok.part Edge20S016S004.holds0_10 0 1793 (by decide +kernel)))

theorem holds19_63 : Block.ok 20 data19_63 :=
  Block.pass (b := (Block.part Edge20S016S004.data0_9 608 2647)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S016S004.holds0_9 608 2647 (by decide +kernel))

theorem holds19_62 : Block.ok 20 data19_62 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S004.data0_8 1750 2169) (Block.part Edge20S016S004.data0_9 0 608))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S004.holds0_8 1750 2169 (by decide +kernel)) (Block.ok.part Edge20S016S004.holds0_9 0 608 (by decide +kernel)))

theorem holds19_61 : Block.ok 20 data19_61 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S004.data0_7 2932 987) (Block.part Edge20S016S004.data0_8 0 1750))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S004.holds0_7 2932 987 (by decide +kernel)) (Block.ok.part Edge20S016S004.holds0_8 0 1750 (by decide +kernel)))

theorem holds19_60 : Block.ok 20 data19_60 :=
  Block.pass (b := (Block.part Edge20S016S004.data0_7 297 2635)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S016S004.holds0_7 297 2635 (by decide +kernel))

theorem holds19_59 : Block.ok 20 data19_59 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S004.data0_6 1420 2499) (Block.part Edge20S016S004.data0_7 0 297))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S004.holds0_6 1420 2499 (by decide +kernel)) (Block.ok.part Edge20S016S004.holds0_7 0 297 (by decide +kernel)))

theorem holds19_58 : Block.ok 20 data19_58 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S004.data0_5 2539 1380) (Block.part Edge20S016S004.data0_6 0 1420))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S004.holds0_5 2539 1380 (by decide +kernel)) (Block.ok.part Edge20S016S004.holds0_6 0 1420 (by decide +kernel)))

theorem holds19_57 : Block.ok 20 data19_57 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S004.data0_4 3673 246) (Block.part Edge20S016S004.data0_5 0 2539))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S004.holds0_4 3673 246 (by decide +kernel)) (Block.ok.part Edge20S016S004.holds0_5 0 2539 (by decide +kernel)))

theorem holds19_56 : Block.ok 20 data19_56 :=
  Block.pass (b := (Block.part Edge20S016S004.data0_4 732 2941)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S016S004.holds0_4 732 2941 (by decide +kernel))

theorem holds19_55 : Block.ok 20 data19_55 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S004.data0_3 1467 2452) (Block.part Edge20S016S004.data0_4 0 732))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S004.holds0_3 1467 2452 (by decide +kernel)) (Block.ok.part Edge20S016S004.holds0_4 0 732 (by decide +kernel)))

theorem holds19_54 : Block.ok 20 data19_54 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S004.data0_2 2044 1875) (Block.part Edge20S016S004.data0_3 0 1467))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S004.holds0_2 2044 1875 (by decide +kernel)) (Block.ok.part Edge20S016S004.holds0_3 0 1467 (by decide +kernel)))

theorem holds19_53 : Block.ok 20 data19_53 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S004.data0_1 2697 1222) (Block.part Edge20S016S004.data0_2 0 2044))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S004.holds0_1 2697 1222 (by decide +kernel)) (Block.ok.part Edge20S016S004.holds0_2 0 2044 (by decide +kernel)))

theorem holds19_52 : Block.ok 20 data19_52 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S004.data0_0 3382 537) (Block.part Edge20S016S004.data0_1 0 2697))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S004.holds0_0 3382 537 (by decide +kernel)) (Block.ok.part Edge20S016S004.holds0_1 0 2697 (by decide +kernel)))

theorem holds19_51 : Block.ok 20 data19_51 :=
  Block.pass (b := (Block.part Edge20S016S004.data0_0 342 3040)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S016S004.holds0_0 342 3040 (by decide +kernel))

theorem holds19_50 : Block.ok 20 data19_50 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S003.data0_10 1459 2460) (Block.part Edge20S016S004.data0_0 0 342))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S003.holds0_10 1459 2460 (by decide +kernel)) (Block.ok.part Edge20S016S004.holds0_0 0 342 (by decide +kernel)))

theorem holds19_49 : Block.ok 20 data19_49 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S003.data0_9 2507 1412) (Block.part Edge20S016S003.data0_10 0 1459))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S003.holds0_9 2507 1412 (by decide +kernel)) (Block.ok.part Edge20S016S003.holds0_10 0 1459 (by decide +kernel)))

theorem holds19_48 : Block.ok 20 data19_48 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S003.data0_8 3523 396) (Block.part Edge20S016S003.data0_9 0 2507))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S003.holds0_8 3523 396 (by decide +kernel)) (Block.ok.part Edge20S016S003.holds0_9 0 2507 (by decide +kernel)))

theorem holds19_47 : Block.ok 20 data19_47 :=
  Block.pass (b := (Block.part Edge20S016S003.data0_8 625 2898)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S016S003.holds0_8 625 2898 (by decide +kernel))

theorem holds19_46 : Block.ok 20 data19_46 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S003.data0_7 1796 2123) (Block.part Edge20S016S003.data0_8 0 625))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S003.holds0_7 1796 2123 (by decide +kernel)) (Block.ok.part Edge20S016S003.holds0_8 0 625 (by decide +kernel)))

theorem holds19_45 : Block.ok 20 data19_45 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S003.data0_6 2969 950) (Block.part Edge20S016S003.data0_7 0 1796))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S003.holds0_6 2969 950 (by decide +kernel)) (Block.ok.part Edge20S016S003.holds0_7 0 1796 (by decide +kernel)))

theorem holds19_44 : Block.ok 20 data19_44 :=
  Block.pass (b := (Block.part Edge20S016S003.data0_6 194 2775)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S016S003.holds0_6 194 2775 (by decide +kernel))

theorem holds19_43 : Block.ok 20 data19_43 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S003.data0_5 1646 2273) (Block.part Edge20S016S003.data0_6 0 194))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S003.holds0_5 1646 2273 (by decide +kernel)) (Block.ok.part Edge20S016S003.holds0_6 0 194 (by decide +kernel)))

theorem holds19_42 : Block.ok 20 data19_42 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S003.data0_4 2977 942) (Block.part Edge20S016S003.data0_5 0 1646))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S003.holds0_4 2977 942 (by decide +kernel)) (Block.ok.part Edge20S016S003.holds0_5 0 1646 (by decide +kernel)))

theorem holds19_41 : Block.ok 20 data19_41 :=
  Block.pass (b := (Block.part Edge20S016S003.data0_4 214 2763)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S016S003.holds0_4 214 2763 (by decide +kernel))

theorem holds19_40 : Block.ok 20 data19_40 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S003.data0_3 1455 2464) (Block.part Edge20S016S003.data0_4 0 214))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S003.holds0_3 1455 2464 (by decide +kernel)) (Block.ok.part Edge20S016S003.holds0_4 0 214 (by decide +kernel)))

theorem holds19_39 : Block.ok 20 data19_39 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S003.data0_2 2554 1365) (Block.part Edge20S016S003.data0_3 0 1455))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S003.holds0_2 2554 1365 (by decide +kernel)) (Block.ok.part Edge20S016S003.holds0_3 0 1455 (by decide +kernel)))

theorem holds19_38 : Block.ok 20 data19_38 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S003.data0_1 3389 530) (Block.part Edge20S016S003.data0_2 0 2554))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S003.holds0_1 3389 530 (by decide +kernel)) (Block.ok.part Edge20S016S003.holds0_2 0 2554 (by decide +kernel)))

theorem holds19_37 : Block.ok 20 data19_37 :=
  Block.pass (b := (Block.part Edge20S016S003.data0_1 239 3150)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S016S003.holds0_1 239 3150 (by decide +kernel))

theorem holds19_36 : Block.ok 20 data19_36 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S003.data0_0 955 2963) (Block.part Edge20S016S003.data0_1 0 239))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S003.holds0_0 955 2963 (by decide +kernel)) (Block.ok.part Edge20S016S003.holds0_1 0 239 (by decide +kernel)))

theorem holds19_35 : Block.ok 20 data19_35 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S002.data0_10 1505 2414) (Block.part Edge20S016S003.data0_0 0 955))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S002.holds0_10 1505 2414 (by decide +kernel)) (Block.ok.part Edge20S016S003.holds0_0 0 955 (by decide +kernel)))

theorem holds19_34 : Block.ok 20 data19_34 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S002.data0_9 1765 2154) (Block.part Edge20S016S002.data0_10 0 1505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S002.holds0_9 1765 2154 (by decide +kernel)) (Block.ok.part Edge20S016S002.holds0_10 0 1505 (by decide +kernel)))

theorem holds19_33 : Block.ok 20 data19_33 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S002.data0_8 2145 1774) (Block.part Edge20S016S002.data0_9 0 1765))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S002.holds0_8 2145 1774 (by decide +kernel)) (Block.ok.part Edge20S016S002.holds0_9 0 1765 (by decide +kernel)))

theorem holds19_32 : Block.ok 20 data19_32 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S002.data0_7 2632 1287) (Block.part Edge20S016S002.data0_8 0 2145))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S002.holds0_7 2632 1287 (by decide +kernel)) (Block.ok.part Edge20S016S002.holds0_8 0 2145 (by decide +kernel)))

theorem holds19_31 : Block.ok 20 data19_31 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S002.data0_6 3075 844) (Block.part Edge20S016S002.data0_7 0 2632))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S002.holds0_6 3075 844 (by decide +kernel)) (Block.ok.part Edge20S016S002.holds0_7 0 2632 (by decide +kernel)))

theorem holds19_30 : Block.ok 20 data19_30 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S002.data0_5 3298 621) (Block.part Edge20S016S002.data0_6 0 3075))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S002.holds0_5 3298 621 (by decide +kernel)) (Block.ok.part Edge20S016S002.holds0_6 0 3075 (by decide +kernel)))

theorem holds19_29 : Block.ok 20 data19_29 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S002.data0_4 3597 322) (Block.part Edge20S016S002.data0_5 0 3298))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S002.holds0_4 3597 322 (by decide +kernel)) (Block.ok.part Edge20S016S002.holds0_5 0 3298 (by decide +kernel)))

theorem holds19_28 : Block.ok 20 data19_28 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S002.data0_3 3883 36) (Block.part Edge20S016S002.data0_4 0 3597))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S002.holds0_3 3883 36 (by decide +kernel)) (Block.ok.part Edge20S016S002.holds0_4 0 3597 (by decide +kernel)))

theorem holds19_27 : Block.ok 20 data19_27 :=
  Block.pass (b := (Block.part Edge20S016S002.data0_3 228 3655)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S016S002.holds0_3 228 3655 (by decide +kernel))

theorem holds19_26 : Block.ok 20 data19_26 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S002.data0_2 380 3539) (Block.part Edge20S016S002.data0_3 0 228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S002.holds0_2 380 3539 (by decide +kernel)) (Block.ok.part Edge20S016S002.holds0_3 0 228 (by decide +kernel)))

theorem holds19_25 : Block.ok 20 data19_25 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S002.data0_1 681 3238) (Block.part Edge20S016S002.data0_2 0 380))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S002.holds0_1 681 3238 (by decide +kernel)) (Block.ok.part Edge20S016S002.holds0_2 0 380 (by decide +kernel)))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.add (Block.part Edge20S016S002.data0_0 939 2979) (Block.part Edge20S016S002.data0_1 0 681))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016S002.holds0_0 939 2979 (by decide +kernel)) (Block.ok.part Edge20S016S002.holds0_1 0 681 (by decide +kernel)))
