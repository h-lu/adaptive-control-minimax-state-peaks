module

public import PeakReview.Proofs.Edge16S069.Part00047

/-! Terminal root 16. The kernel checks every transition on 167,065 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_33 599 3429) (Block.part data19_34 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 599 3429 (by decide +kernel)) (Block.ok.part holds19_34 0 970 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_32 256 3772) (Block.part data19_33 0 599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 256 3772 (by decide +kernel)) (Block.ok.part holds19_33 0 599 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_30 3859 169) (Block.add data19_31 (Block.part data19_32 0 256)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 3859 169 (by decide +kernel)) (Block.ok.add holds19_31 (Block.ok.part holds19_32 0 256 (by decide +kernel))))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_29 3543 484) (Block.part data19_30 0 3859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 3543 484 (by decide +kernel)) (Block.ok.part holds19_30 0 3859 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_28 3096 932) (Block.part data19_29 0 3543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 3096 932 (by decide +kernel)) (Block.ok.part holds19_29 0 3543 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_27 2831 1197) (Block.part data19_28 0 3096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 2831 1197 (by decide +kernel)) (Block.ok.part holds19_28 0 3096 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_26 2580 1448) (Block.part data19_27 0 2831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 2580 1448 (by decide +kernel)) (Block.ok.part holds19_27 0 2831 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_25 2373 1655) (Block.part data19_26 0 2580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 2373 1655 (by decide +kernel)) (Block.ok.part holds19_26 0 2580 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_24 2187 1841) (Block.part data19_25 0 2373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2187 1841 (by decide +kernel)) (Block.ok.part holds19_25 0 2373 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_23 2103 1924) (Block.part data19_24 0 2187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 2103 1924 (by decide +kernel)) (Block.ok.part holds19_24 0 2187 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_22 1865 2163) (Block.part data19_23 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1865 2163 (by decide +kernel)) (Block.ok.part holds19_23 0 2103 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_21 1747 2281) (Block.part data19_22 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1747 2281 (by decide +kernel)) (Block.ok.part holds19_22 0 1865 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_20 1588 2440) (Block.part data19_21 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1588 2440 (by decide +kernel)) (Block.ok.part holds19_21 0 1747 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_19 1400 2628) (Block.part data19_20 0 1588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1400 2628 (by decide +kernel)) (Block.ok.part holds19_20 0 1588 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_18 1125 2903) (Block.part data19_19 0 1400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1125 2903 (by decide +kernel)) (Block.ok.part holds19_19 0 1400 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_17 1048 2979) (Block.part data19_18 0 1125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1048 2979 (by decide +kernel)) (Block.ok.part holds19_18 0 1125 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_16 757 3271) (Block.part data19_17 0 1048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 757 3271 (by decide +kernel)) (Block.ok.part holds19_17 0 1048 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_15 442 3586) (Block.part data19_16 0 757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 442 3586 (by decide +kernel)) (Block.ok.part holds19_16 0 757 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_14 197 3831) (Block.part data19_15 0 442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 197 3831 (by decide +kernel)) (Block.ok.part holds19_15 0 442 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 230 3798) (Block.part data19_14 0 197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 230 3798 (by decide +kernel)) (Block.ok.part holds19_14 0 197 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 323 3705) (Block.part data19_13 0 230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 323 3705 (by decide +kernel)) (Block.ok.part holds19_13 0 230 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 143 3884) (Block.part data19_12 0 323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 143 3884 (by decide +kernel)) (Block.ok.part holds19_12 0 323 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_9 3994 34) (Block.add data19_10 (Block.part data19_11 0 143)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3994 34 (by decide +kernel)) (Block.ok.add holds19_10 (Block.ok.part holds19_11 0 143 (by decide +kernel))))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_8 3910 118) (Block.part data19_9 0 3994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3910 118 (by decide +kernel)) (Block.ok.part holds19_9 0 3994 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 3894 134) (Block.part data19_8 0 3910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3894 134 (by decide +kernel)) (Block.ok.part holds19_8 0 3910 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 4021 7) (Block.part data19_7 0 3894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 4021 7 (by decide +kernel)) (Block.ok.part holds19_7 0 3894 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.part data19_6 17 4004)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_6 17 4004 (by decide +kernel))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 4011 17) (Block.add data19_5 (Block.part data19_6 0 17)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 4011 17 (by decide +kernel)) (Block.ok.add holds19_5 (Block.ok.part holds19_6 0 17 (by decide +kernel))))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 3899 129) (Block.part data19_4 0 4011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3899 129 (by decide +kernel)) (Block.ok.part holds19_4 0 4011 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3879 149) (Block.part data19_3 0 3899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3879 149 (by decide +kernel)) (Block.ok.part holds19_3 0 3899 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3961 67) (Block.part data19_2 0 3879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3961 67 (by decide +kernel)) (Block.ok.part holds19_2 0 3879 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3978 49) (Block.part data19_1 0 3961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3978 49 (by decide +kernel)) (Block.ok.part holds19_1 0 3961 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3978)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3978 (by decide +kernel))

theorem holds17_53 : Block.ok 16 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_63 2985 990) data18_64)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_63 2985 990 (by decide +kernel)) holds18_64)

theorem holds17_52 : Block.ok 16 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_62 2002 1973) (Block.part data18_63 0 2985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_62 2002 1973 (by decide +kernel)) (Block.ok.part holds18_63 0 2985 (by decide +kernel)))

theorem holds17_51 : Block.ok 16 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_61 1070 2905) (Block.part data18_62 0 2002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_61 1070 2905 (by decide +kernel)) (Block.ok.part holds18_62 0 2002 (by decide +kernel)))

theorem holds17_50 : Block.ok 16 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_60 124 3851) (Block.part data18_61 0 1070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_60 124 3851 (by decide +kernel)) (Block.ok.part holds18_61 0 1070 (by decide +kernel)))

theorem holds17_49 : Block.ok 16 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_58 3113 862) (Block.add data18_59 (Block.part data18_60 0 124)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_58 3113 862 (by decide +kernel)) (Block.ok.add holds18_59 (Block.ok.part holds18_60 0 124 (by decide +kernel))))

theorem holds17_48 : Block.ok 16 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_57 2096 1879) (Block.part data18_58 0 3113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 2096 1879 (by decide +kernel)) (Block.ok.part holds18_58 0 3113 (by decide +kernel)))

theorem holds17_47 : Block.ok 16 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_56 995 2980) (Block.part data18_57 0 2096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 995 2980 (by decide +kernel)) (Block.ok.part holds18_57 0 2096 (by decide +kernel)))

theorem holds17_46 : Block.ok 16 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_54 3828 147) (Block.add data18_55 (Block.part data18_56 0 995)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 3828 147 (by decide +kernel)) (Block.ok.add holds18_55 (Block.ok.part holds18_56 0 995 (by decide +kernel))))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_53 2838 1137) (Block.part data18_54 0 3828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 2838 1137 (by decide +kernel)) (Block.ok.part holds18_54 0 3828 (by decide +kernel)))
