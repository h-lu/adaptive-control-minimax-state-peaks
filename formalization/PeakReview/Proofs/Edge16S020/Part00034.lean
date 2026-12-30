module

public import PeakReview.Proofs.Edge16S020.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,301 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_67 : Block.ok 16 data20_67 :=
  Block.pass (b := (Block.add (Block.part data21_66 99 3890) (Block.part data21_67 0 84))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_66 99 3890 (by decide +kernel)) (Block.ok.part holds21_67 0 84 (by decide +kernel)))

theorem holds20_66 : Block.ok 16 data20_66 :=
  Block.pass (b := (Block.add (Block.part data21_65 205 3785) (Block.part data21_66 0 99))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_65 205 3785 (by decide +kernel)) (Block.ok.part holds21_66 0 99 (by decide +kernel)))

theorem holds20_65 : Block.ok 16 data20_65 :=
  Block.pass (b := (Block.add (Block.part data21_64 175 3814) (Block.part data21_65 0 205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_64 175 3814 (by decide +kernel)) (Block.ok.part holds21_65 0 205 (by decide +kernel)))

theorem holds20_64 : Block.ok 16 data20_64 :=
  Block.pass (b := (Block.add (Block.part data21_63 61 3929) (Block.part data21_64 0 175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_63 61 3929 (by decide +kernel)) (Block.ok.part holds21_64 0 175 (by decide +kernel)))

theorem holds20_63 : Block.ok 16 data20_63 :=
  Block.pass (b := (Block.add (Block.part data21_61 3761 228) (Block.add data21_62 (Block.part data21_63 0 61)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_61 3761 228 (by decide +kernel)) (Block.ok.add holds21_62 (Block.ok.part holds21_63 0 61 (by decide +kernel))))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.add (Block.part data21_60 3465 525) (Block.part data21_61 0 3761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_60 3465 525 (by decide +kernel)) (Block.ok.part holds21_61 0 3761 (by decide +kernel)))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.add (Block.part data21_59 3326 663) (Block.part data21_60 0 3465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_59 3326 663 (by decide +kernel)) (Block.ok.part holds21_60 0 3465 (by decide +kernel)))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part data21_58 3215 775) (Block.part data21_59 0 3326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_58 3215 775 (by decide +kernel)) (Block.ok.part holds21_59 0 3326 (by decide +kernel)))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part data21_57 3048 941) (Block.part data21_58 0 3215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_57 3048 941 (by decide +kernel)) (Block.ok.part holds21_58 0 3215 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_56 2927 1062) (Block.part data21_57 0 3048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 2927 1062 (by decide +kernel)) (Block.ok.part holds21_57 0 3048 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_55 2778 1212) (Block.part data21_56 0 2927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 2778 1212 (by decide +kernel)) (Block.ok.part holds21_56 0 2927 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_54 2619 1370) (Block.part data21_55 0 2778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 2619 1370 (by decide +kernel)) (Block.ok.part holds21_55 0 2778 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_53 2474 1516) (Block.part data21_54 0 2619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 2474 1516 (by decide +kernel)) (Block.ok.part holds21_54 0 2619 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_52 2281 1708) (Block.part data21_53 0 2474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 2281 1708 (by decide +kernel)) (Block.ok.part holds21_53 0 2474 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_51 2265 1724) (Block.part data21_52 0 2281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 2265 1724 (by decide +kernel)) (Block.ok.part holds21_52 0 2281 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_50 2268 1722) (Block.part data21_51 0 2265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 2268 1722 (by decide +kernel)) (Block.ok.part holds21_51 0 2265 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_49 2172 1817) (Block.part data21_50 0 2268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 2172 1817 (by decide +kernel)) (Block.ok.part holds21_50 0 2268 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_48 2024 1966) (Block.part data21_49 0 2172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 2024 1966 (by decide +kernel)) (Block.ok.part holds21_49 0 2172 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_47 1909 2080) (Block.part data21_48 0 2024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 1909 2080 (by decide +kernel)) (Block.ok.part holds21_48 0 2024 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_46 1637 2353) (Block.part data21_47 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 1637 2353 (by decide +kernel)) (Block.ok.part holds21_47 0 1909 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_45 1520 2469) (Block.part data21_46 0 1637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 1520 2469 (by decide +kernel)) (Block.ok.part holds21_46 0 1637 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_44 1304 2685) (Block.part data21_45 0 1520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 1304 2685 (by decide +kernel)) (Block.ok.part holds21_45 0 1520 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_43 1069 2921) (Block.part data21_44 0 1304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 1069 2921 (by decide +kernel)) (Block.ok.part holds21_44 0 1304 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_42 984 3005) (Block.part data21_43 0 1069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 984 3005 (by decide +kernel)) (Block.ok.part holds21_43 0 1069 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_41 932 3058) (Block.part data21_42 0 984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 932 3058 (by decide +kernel)) (Block.ok.part holds21_42 0 984 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_40 692 3297) (Block.part data21_41 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 692 3297 (by decide +kernel)) (Block.ok.part holds21_41 0 932 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_39 460 3529) (Block.part data21_40 0 692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 460 3529 (by decide +kernel)) (Block.ok.part holds21_40 0 692 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_38 247 3743) (Block.part data21_39 0 460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 247 3743 (by decide +kernel)) (Block.ok.part holds21_39 0 460 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_37 218 3771) (Block.part data21_38 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 218 3771 (by decide +kernel)) (Block.ok.part holds21_38 0 247 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_36 210 3780) (Block.part data21_37 0 218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 210 3780 (by decide +kernel)) (Block.ok.part holds21_37 0 218 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_35 229 3760) (Block.part data21_36 0 210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 229 3760 (by decide +kernel)) (Block.ok.part holds21_36 0 210 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_34 239 3750) (Block.part data21_35 0 229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 239 3750 (by decide +kernel)) (Block.ok.part holds21_35 0 229 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_33 234 3756) (Block.part data21_34 0 239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 234 3756 (by decide +kernel)) (Block.ok.part holds21_34 0 239 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_32 188 3801) (Block.part data21_33 0 234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 188 3801 (by decide +kernel)) (Block.ok.part holds21_33 0 234 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_31 136 3854) (Block.part data21_32 0 188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 136 3854 (by decide +kernel)) (Block.ok.part holds21_32 0 188 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_30 73 3916) (Block.part data21_31 0 136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 73 3916 (by decide +kernel)) (Block.ok.part holds21_31 0 136 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_29 13 3977) (Block.part data21_30 0 73))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 13 3977 (by decide +kernel)) (Block.ok.part holds21_30 0 73 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_28 120 3869) (Block.part data21_29 0 13))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 120 3869 (by decide +kernel)) (Block.ok.part holds21_29 0 13 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_27 153 3836) (Block.part data21_28 0 120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 153 3836 (by decide +kernel)) (Block.ok.part holds21_28 0 120 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_26 366 3624) (Block.part data21_27 0 153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 366 3624 (by decide +kernel)) (Block.ok.part holds21_27 0 153 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_25 624 3365) (Block.part data21_26 0 366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 624 3365 (by decide +kernel)) (Block.ok.part holds21_26 0 366 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_24 734 3256) (Block.part data21_25 0 624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 734 3256 (by decide +kernel)) (Block.ok.part holds21_25 0 624 (by decide +kernel)))
