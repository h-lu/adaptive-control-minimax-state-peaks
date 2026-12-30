module

public import PeakReview.Proofs.Edge20S017.Part00027

/-! Terminal root 20. The kernel checks every transition on 167,572 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1680 2266) (Block.part data20_6 0 1310))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1680 2266 (by decide +kernel)) (Block.ok.part holds20_6 0 1310 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 2016 1930) (Block.part data20_5 0 1680))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2016 1930 (by decide +kernel)) (Block.ok.part holds20_5 0 1680 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2331 1615) (Block.part data20_4 0 2016))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2331 1615 (by decide +kernel)) (Block.ok.part holds20_4 0 2016 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2756 1190) (Block.part data20_3 0 2331))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2756 1190 (by decide +kernel)) (Block.ok.part holds20_3 0 2331 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3160 786) (Block.part data20_2 0 2756))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3160 786 (by decide +kernel)) (Block.ok.part holds20_2 0 2756 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3568 378) (Block.part data20_1 0 3160))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3568 378 (by decide +kernel)) (Block.ok.part holds20_1 0 3160 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3568)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3568 (by decide +kernel))

theorem holds18_58 : Block.ok 20 data18_58 :=
  Block.pass (b := (Block.part data19_53 1653 2340)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_53 1653 2340 (by decide +kernel))

theorem holds18_57 : Block.ok 20 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_52 2869 1123) (Block.part data19_53 0 1653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 2869 1123 (by decide +kernel)) (Block.ok.part holds19_53 0 1653 (by decide +kernel)))

theorem holds18_56 : Block.ok 20 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_51 3957 35) (Block.part data19_52 0 2869))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 3957 35 (by decide +kernel)) (Block.ok.part holds19_52 0 2869 (by decide +kernel)))

theorem holds18_55 : Block.ok 20 data18_55 :=
  Block.pass (b := (Block.part data19_51 948 3009)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_51 948 3009 (by decide +kernel))

theorem holds18_54 : Block.ok 20 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_50 1677 2315) (Block.part data19_51 0 948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 1677 2315 (by decide +kernel)) (Block.ok.part holds19_51 0 948 (by decide +kernel)))

theorem holds18_53 : Block.ok 20 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_49 2354 1639) (Block.part data19_50 0 1677))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 2354 1639 (by decide +kernel)) (Block.ok.part holds19_50 0 1677 (by decide +kernel)))

theorem holds18_52 : Block.ok 20 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_48 3112 880) (Block.part data19_49 0 2354))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 3112 880 (by decide +kernel)) (Block.ok.part holds19_49 0 2354 (by decide +kernel)))

theorem holds18_51 : Block.ok 20 data18_51 :=
  Block.pass (b := (Block.part data19_48 25 3087)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_48 25 3087 (by decide +kernel))

theorem holds18_50 : Block.ok 20 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_47 940 3052) (Block.part data19_48 0 25))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 940 3052 (by decide +kernel)) (Block.ok.part holds19_48 0 25 (by decide +kernel)))

theorem holds18_49 : Block.ok 20 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_46 1852 2140) (Block.part data19_47 0 940))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 1852 2140 (by decide +kernel)) (Block.ok.part holds19_47 0 940 (by decide +kernel)))

theorem holds18_48 : Block.ok 20 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_45 2685 1307) (Block.part data19_46 0 1852))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 2685 1307 (by decide +kernel)) (Block.ok.part holds19_46 0 1852 (by decide +kernel)))

theorem holds18_47 : Block.ok 20 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_44 3412 581) (Block.part data19_45 0 2685))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 3412 581 (by decide +kernel)) (Block.ok.part holds19_45 0 2685 (by decide +kernel)))

theorem holds18_46 : Block.ok 20 data18_46 :=
  Block.pass (b := (Block.part data19_44 258 3154)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_44 258 3154 (by decide +kernel))

theorem holds18_45 : Block.ok 20 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_43 1035 2957) (Block.part data19_44 0 258))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 1035 2957 (by decide +kernel)) (Block.ok.part holds19_44 0 258 (by decide +kernel)))

theorem holds18_44 : Block.ok 20 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_42 1657 2335) (Block.part data19_43 0 1035))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 1657 2335 (by decide +kernel)) (Block.ok.part holds19_43 0 1035 (by decide +kernel)))

theorem holds18_43 : Block.ok 20 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_41 2255 1737) (Block.part data19_42 0 1657))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 2255 1737 (by decide +kernel)) (Block.ok.part holds19_42 0 1657 (by decide +kernel)))

theorem holds18_42 : Block.ok 20 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_40 2836 1156) (Block.part data19_41 0 2255))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 2836 1156 (by decide +kernel)) (Block.ok.part holds19_41 0 2255 (by decide +kernel)))

theorem holds18_41 : Block.ok 20 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_39 3424 569) (Block.part data19_40 0 2836))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 3424 569 (by decide +kernel)) (Block.ok.part holds19_40 0 2836 (by decide +kernel)))

theorem holds18_40 : Block.ok 20 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_38 3852 140) (Block.part data19_39 0 3424))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 3852 140 (by decide +kernel)) (Block.ok.part holds19_39 0 3424 (by decide +kernel)))

theorem holds18_39 : Block.ok 20 data18_39 :=
  Block.pass (b := (Block.part data19_38 168 3684)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_38 168 3684 (by decide +kernel))

theorem holds18_38 : Block.ok 20 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_37 437 3555) (Block.part data19_38 0 168))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 437 3555 (by decide +kernel)) (Block.ok.part holds19_38 0 168 (by decide +kernel)))

theorem holds18_37 : Block.ok 20 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_36 815 3177) (Block.part data19_37 0 437))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 815 3177 (by decide +kernel)) (Block.ok.part holds19_37 0 437 (by decide +kernel)))

theorem holds18_36 : Block.ok 20 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_35 1077 2915) (Block.part data19_36 0 815))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 1077 2915 (by decide +kernel)) (Block.ok.part holds19_36 0 815 (by decide +kernel)))

theorem holds18_35 : Block.ok 20 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_34 1502 2491) (Block.part data19_35 0 1077))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 1502 2491 (by decide +kernel)) (Block.ok.part holds19_35 0 1077 (by decide +kernel)))

theorem holds18_34 : Block.ok 20 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_33 2012 1980) (Block.part data19_34 0 1502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 2012 1980 (by decide +kernel)) (Block.ok.part holds19_34 0 1502 (by decide +kernel)))

theorem holds18_33 : Block.ok 20 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_32 2467 1525) (Block.part data19_33 0 2012))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 2467 1525 (by decide +kernel)) (Block.ok.part holds19_33 0 2012 (by decide +kernel)))

theorem holds18_32 : Block.ok 20 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_31 2921 1071) (Block.part data19_32 0 2467))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 2921 1071 (by decide +kernel)) (Block.ok.part holds19_32 0 2467 (by decide +kernel)))

theorem holds18_31 : Block.ok 20 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_30 3215 777) (Block.part data19_31 0 2921))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 3215 777 (by decide +kernel)) (Block.ok.part holds19_31 0 2921 (by decide +kernel)))

theorem holds18_30 : Block.ok 20 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_29 3344 649) (Block.part data19_30 0 3215))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 3344 649 (by decide +kernel)) (Block.ok.part holds19_30 0 3215 (by decide +kernel)))

theorem holds18_29 : Block.ok 20 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_28 3440 552) (Block.part data19_29 0 3344))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 3440 552 (by decide +kernel)) (Block.ok.part holds19_29 0 3344 (by decide +kernel)))

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_27 3466 526) (Block.part data19_28 0 3440))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 3466 526 (by decide +kernel)) (Block.ok.part holds19_28 0 3440 (by decide +kernel)))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_26 3269 723) (Block.part data19_27 0 3466))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 3269 723 (by decide +kernel)) (Block.ok.part holds19_27 0 3466 (by decide +kernel)))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_25 3201 791) (Block.part data19_26 0 3269))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3201 791 (by decide +kernel)) (Block.ok.part holds19_26 0 3269 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_24 3072 921) (Block.part data19_25 0 3201))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3072 921 (by decide +kernel)) (Block.ok.part holds19_25 0 3201 (by decide +kernel)))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_23 3124 868) (Block.part data19_24 0 3072))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3124 868 (by decide +kernel)) (Block.ok.part holds19_24 0 3072 (by decide +kernel)))
