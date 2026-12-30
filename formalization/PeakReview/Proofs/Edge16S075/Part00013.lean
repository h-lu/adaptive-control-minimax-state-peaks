module

public import PeakReview.Proofs.Edge16S075.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,737 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S001.data0_1 1580 2173) (Block.part Edge16S075S001.data0_2 0 1588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S001.holds0_1 1580 2173 (by decide +kernel)) (Block.ok.part Edge16S075S001.holds0_2 0 1588 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S001.data0_0 1691 2062) (Block.part Edge16S075S001.data0_1 0 1580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S001.holds0_0 1691 2062 (by decide +kernel)) (Block.ok.part Edge16S075S001.holds0_1 0 1580 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S000.data0_11 1854 1899) (Block.part Edge16S075S001.data0_0 0 1691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S000.holds0_11 1854 1899 (by decide +kernel)) (Block.ok.part Edge16S075S001.holds0_0 0 1691 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S000.data0_10 2086 1667) (Block.part Edge16S075S000.data0_11 0 1854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S000.holds0_10 2086 1667 (by decide +kernel)) (Block.ok.part Edge16S075S000.holds0_11 0 1854 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S000.data0_9 1890 1863) (Block.part Edge16S075S000.data0_10 0 2086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S000.holds0_9 1890 1863 (by decide +kernel)) (Block.ok.part Edge16S075S000.holds0_10 0 2086 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S000.data0_8 1670 2083) (Block.part Edge16S075S000.data0_9 0 1890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S000.holds0_8 1670 2083 (by decide +kernel)) (Block.ok.part Edge16S075S000.holds0_9 0 1890 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S000.data0_7 1620 2133) (Block.part Edge16S075S000.data0_8 0 1670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S000.holds0_7 1620 2133 (by decide +kernel)) (Block.ok.part Edge16S075S000.holds0_8 0 1670 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S000.data0_6 1487 2266) (Block.part Edge16S075S000.data0_7 0 1620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S000.holds0_6 1487 2266 (by decide +kernel)) (Block.ok.part Edge16S075S000.holds0_7 0 1620 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S000.data0_5 1505 2248) (Block.part Edge16S075S000.data0_6 0 1487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S000.holds0_5 1505 2248 (by decide +kernel)) (Block.ok.part Edge16S075S000.holds0_6 0 1487 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S000.data0_4 1860 1893) (Block.part Edge16S075S000.data0_5 0 1505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S000.holds0_4 1860 1893 (by decide +kernel)) (Block.ok.part Edge16S075S000.holds0_5 0 1505 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S000.data0_3 2077 1676) (Block.part Edge16S075S000.data0_4 0 1860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S000.holds0_3 2077 1676 (by decide +kernel)) (Block.ok.part Edge16S075S000.holds0_4 0 1860 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S000.data0_2 2315 1438) (Block.part Edge16S075S000.data0_3 0 2077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S000.holds0_2 2315 1438 (by decide +kernel)) (Block.ok.part Edge16S075S000.holds0_3 0 2077 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S000.data0_1 2587 1166) (Block.part Edge16S075S000.data0_2 0 2315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S000.holds0_1 2587 1166 (by decide +kernel)) (Block.ok.part Edge16S075S000.holds0_2 0 2315 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S000.data0_0 3098 655) (Block.part Edge16S075S000.data0_1 0 2587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S000.holds0_0 3098 655 (by decide +kernel)) (Block.ok.part Edge16S075S000.holds0_1 0 2587 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part Edge16S075S000.data0_0 0 3098)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S075S000.holds0_0 0 3098 (by decide +kernel))

theorem holds22_61 : Block.ok 16 data22_61 :=
  Block.pass (b := (Block.add (Block.part data23_55 3872 151) data23_56)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_55 3872 151 (by decide +kernel)) holds23_56)

theorem holds22_60 : Block.ok 16 data22_60 :=
  Block.pass (b := (Block.add (Block.part data23_54 3844 179) (Block.part data23_55 0 3872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_54 3844 179 (by decide +kernel)) (Block.ok.part holds23_55 0 3872 (by decide +kernel)))

theorem holds22_59 : Block.ok 16 data22_59 :=
  Block.pass (b := (Block.add (Block.part data23_53 3785 238) (Block.part data23_54 0 3844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_53 3785 238 (by decide +kernel)) (Block.ok.part holds23_54 0 3844 (by decide +kernel)))

theorem holds22_58 : Block.ok 16 data22_58 :=
  Block.pass (b := (Block.add (Block.part data23_52 3750 273) (Block.part data23_53 0 3785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_52 3750 273 (by decide +kernel)) (Block.ok.part holds23_53 0 3785 (by decide +kernel)))

theorem holds22_57 : Block.ok 16 data22_57 :=
  Block.pass (b := (Block.add (Block.part data23_51 3769 254) (Block.part data23_52 0 3750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_51 3769 254 (by decide +kernel)) (Block.ok.part holds23_52 0 3750 (by decide +kernel)))

theorem holds22_56 : Block.ok 16 data22_56 :=
  Block.pass (b := (Block.add (Block.part data23_50 3821 202) (Block.part data23_51 0 3769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_50 3821 202 (by decide +kernel)) (Block.ok.part holds23_51 0 3769 (by decide +kernel)))

theorem holds22_55 : Block.ok 16 data22_55 :=
  Block.pass (b := (Block.add (Block.part data23_49 3960 63) (Block.part data23_50 0 3821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_49 3960 63 (by decide +kernel)) (Block.ok.part holds23_50 0 3821 (by decide +kernel)))

theorem holds22_54 : Block.ok 16 data22_54 :=
  Block.pass (b := (Block.part data23_49 138 3822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_49 138 3822 (by decide +kernel))

theorem holds22_53 : Block.ok 16 data22_53 :=
  Block.pass (b := (Block.add (Block.part data23_48 149 3874) (Block.part data23_49 0 138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_48 149 3874 (by decide +kernel)) (Block.ok.part holds23_49 0 138 (by decide +kernel)))

theorem holds22_52 : Block.ok 16 data22_52 :=
  Block.pass (b := (Block.add (Block.part data23_47 25 3998) (Block.part data23_48 0 149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_47 25 3998 (by decide +kernel)) (Block.ok.part holds23_48 0 149 (by decide +kernel)))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part data23_46 74 3949) (Block.part data23_47 0 25))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_46 74 3949 (by decide +kernel)) (Block.ok.part holds23_47 0 25 (by decide +kernel)))

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part data23_45 106 3917) (Block.part data23_46 0 74))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_45 106 3917 (by decide +kernel)) (Block.ok.part holds23_46 0 74 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.add (Block.part data23_44 161 3862) (Block.part data23_45 0 106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_44 161 3862 (by decide +kernel)) (Block.ok.part holds23_45 0 106 (by decide +kernel)))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part data23_43 145 3878) (Block.part data23_44 0 161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_43 145 3878 (by decide +kernel)) (Block.ok.part holds23_44 0 161 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part data23_42 58 3965) (Block.part data23_43 0 145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 58 3965 (by decide +kernel)) (Block.ok.part holds23_43 0 145 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_41 109 3914) (Block.part data23_42 0 58))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 109 3914 (by decide +kernel)) (Block.ok.part holds23_42 0 58 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_40 284 3739) (Block.part data23_41 0 109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 284 3739 (by decide +kernel)) (Block.ok.part holds23_41 0 109 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_39 373 3650) (Block.part data23_40 0 284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 373 3650 (by decide +kernel)) (Block.ok.part holds23_40 0 284 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_38 567 3456) (Block.part data23_39 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 567 3456 (by decide +kernel)) (Block.ok.part holds23_39 0 373 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_37 863 3161) (Block.part data23_38 0 567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 863 3161 (by decide +kernel)) (Block.ok.part holds23_38 0 567 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_36 1009 3014) (Block.part data23_37 0 863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 1009 3014 (by decide +kernel)) (Block.ok.part holds23_37 0 863 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_35 1161 2862) (Block.part data23_36 0 1009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 1161 2862 (by decide +kernel)) (Block.ok.part holds23_36 0 1009 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_34 1181 2842) (Block.part data23_35 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 1181 2842 (by decide +kernel)) (Block.ok.part holds23_35 0 1161 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_33 1205 2818) (Block.part data23_34 0 1181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 1205 2818 (by decide +kernel)) (Block.ok.part holds23_34 0 1181 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_32 1255 2768) (Block.part data23_33 0 1205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 1255 2768 (by decide +kernel)) (Block.ok.part holds23_33 0 1205 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_31 1478 2545) (Block.part data23_32 0 1255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 1478 2545 (by decide +kernel)) (Block.ok.part holds23_32 0 1255 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_30 1621 2402) (Block.part data23_31 0 1478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 1621 2402 (by decide +kernel)) (Block.ok.part holds23_31 0 1478 (by decide +kernel)))
