module

public import PeakReview.Proofs.Edge20S000.Part00057
public import PeakReview.Proofs.Edge20S001.Part00061
public import PeakReview.Proofs.Edge20S002.Part00063
public import PeakReview.Proofs.Edge20S003.Part00064
public import PeakReview.Proofs.Edge20S004.Part00069
public import PeakReview.Proofs.Edge20S005.Part00061
public import PeakReview.Proofs.Edge20S006.Part00068
public import PeakReview.Proofs.Edge20S007.Part00069
public import PeakReview.Proofs.Edge20S008.Part00078
public import PeakReview.Proofs.Edge20S009.Part00074
public import PeakReview.Proofs.Edge20S010.Part00069
public import PeakReview.Proofs.Edge20S011.Part00074
public import PeakReview.Proofs.Edge20S012.Part00068
public import PeakReview.Proofs.Edge20S013.Part00089
public import PeakReview.Proofs.Edge20S014.Part00089
public import PeakReview.Proofs.Edge20S015.Part00089
public import PeakReview.Proofs.Edge20S016.Part00089
public import PeakReview.Proofs.Edge20S017.Part00093
public import PeakReview.Proofs.Edge20S018.Part00025
public import PeakReview.Proofs.Edge20S019.Part00030
public import PeakReview.Proofs.Edge20S020.Part00031
public import PeakReview.Proofs.Edge20S021.Part00032
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20.Data

/-! Terminal root 20. The kernel checks every transition on 162,561 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part Edge20S020.data0_1 1266 1227) (Block.add Edge20S021.data0_0 Edge20S021.data0_1))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S020.holds0_1 1266 1227 (by decide +kernel)) (Block.ok.add Edge20S021.holds0_0 Edge20S021.holds0_1))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part Edge20S019.data0_0 2451 42) (Block.add Edge20S019.data0_1 (Block.add Edge20S020.data0_0 (Block.part Edge20S020.data0_1 0 1266))))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S019.holds0_0 2451 42 (by decide +kernel)) (Block.ok.add Edge20S019.holds0_1 (Block.ok.add Edge20S020.holds0_0 (Block.ok.part Edge20S020.holds0_1 0 1266 (by decide +kernel)))))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part Edge20S018.data0_0 1067 1425) (Block.add Edge20S018.data0_1 (Block.part Edge20S019.data0_0 0 2451)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S018.holds0_0 1067 1425 (by decide +kernel)) (Block.ok.add Edge20S018.holds0_1 (Block.ok.part Edge20S019.holds0_0 0 2451 (by decide +kernel))))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part Edge20S016.data0_1 2340 153) (Block.add Edge20S017.data0_0 (Block.add Edge20S017.data0_1 (Block.part Edge20S018.data0_0 0 1067))))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S016.holds0_1 2340 153 (by decide +kernel)) (Block.ok.add Edge20S017.holds0_0 (Block.ok.add Edge20S017.holds0_1 (Block.ok.part Edge20S018.holds0_0 0 1067 (by decide +kernel)))))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part Edge20S015.data0_1 929 1564) (Block.add Edge20S016.data0_0 (Block.part Edge20S016.data0_1 0 2340)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S015.holds0_1 929 1564 (by decide +kernel)) (Block.ok.add Edge20S016.holds0_0 (Block.ok.part Edge20S016.holds0_1 0 2340 (by decide +kernel))))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part Edge20S014.data0_0 2324 169) (Block.add Edge20S014.data0_1 (Block.add Edge20S015.data0_0 (Block.part Edge20S015.data0_1 0 929))))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014.holds0_0 2324 169 (by decide +kernel)) (Block.ok.add Edge20S014.holds0_1 (Block.ok.add Edge20S015.holds0_0 (Block.ok.part Edge20S015.holds0_1 0 929 (by decide +kernel)))))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part Edge20S013.data0_0 1135 1357) (Block.add Edge20S013.data0_1 (Block.part Edge20S014.data0_0 0 2324)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013.holds0_0 1135 1357 (by decide +kernel)) (Block.ok.add Edge20S013.holds0_1 (Block.ok.part Edge20S014.holds0_0 0 2324 (by decide +kernel))))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part Edge20S011.data0_1 2331 162) (Block.add Edge20S012.data0_0 (Block.add Edge20S012.data0_1 (Block.part Edge20S013.data0_0 0 1135))))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S011.holds0_1 2331 162 (by decide +kernel)) (Block.ok.add Edge20S012.holds0_0 (Block.ok.add Edge20S012.holds0_1 (Block.ok.part Edge20S013.holds0_0 0 1135 (by decide +kernel)))))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part Edge20S010.data0_1 1247 1246) (Block.add Edge20S011.data0_0 (Block.part Edge20S011.data0_1 0 2331)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S010.holds0_1 1247 1246 (by decide +kernel)) (Block.ok.add Edge20S011.holds0_0 (Block.ok.part Edge20S011.holds0_1 0 2331 (by decide +kernel))))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part Edge20S009.data0_1 155 2338) (Block.add Edge20S010.data0_0 (Block.part Edge20S010.data0_1 0 1247)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S009.holds0_1 155 2338 (by decide +kernel)) (Block.ok.add Edge20S010.holds0_0 (Block.ok.part Edge20S010.holds0_1 0 1247 (by decide +kernel))))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part Edge20S008.data0_0 1525 967) (Block.add Edge20S008.data0_1 (Block.add Edge20S009.data0_0 (Block.part Edge20S009.data0_1 0 155))))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S008.holds0_0 1525 967 (by decide +kernel)) (Block.ok.add Edge20S008.holds0_1 (Block.ok.add Edge20S009.holds0_0 (Block.ok.part Edge20S009.holds0_1 0 155 (by decide +kernel)))))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part Edge20S007.data0_0 211 2282) (Block.add Edge20S007.data0_1 (Block.part Edge20S008.data0_0 0 1525)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S007.holds0_0 211 2282 (by decide +kernel)) (Block.ok.add Edge20S007.holds0_1 (Block.ok.part Edge20S008.holds0_0 0 1525 (by decide +kernel))))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part Edge20S005.data0_1 1743 750) (Block.add Edge20S006.data0_0 (Block.add Edge20S006.data0_1 (Block.part Edge20S007.data0_0 0 211))))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S005.holds0_1 1743 750 (by decide +kernel)) (Block.ok.add Edge20S006.holds0_0 (Block.ok.add Edge20S006.holds0_1 (Block.ok.part Edge20S007.holds0_0 0 211 (by decide +kernel)))))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part Edge20S004.data0_1 1037 1456) (Block.add Edge20S005.data0_0 (Block.part Edge20S005.data0_1 0 1743)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S004.holds0_1 1037 1456 (by decide +kernel)) (Block.ok.add Edge20S005.holds0_0 (Block.ok.part Edge20S005.holds0_1 0 1743 (by decide +kernel))))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part Edge20S003.data0_1 53 2440) (Block.add Edge20S004.data0_0 (Block.part Edge20S004.data0_1 0 1037)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S003.holds0_1 53 2440 (by decide +kernel)) (Block.ok.add Edge20S004.holds0_0 (Block.ok.part Edge20S004.holds0_1 0 1037 (by decide +kernel))))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part Edge20S002.data0_0 1755 738) (Block.add Edge20S002.data0_1 (Block.add Edge20S003.data0_0 (Block.part Edge20S003.data0_1 0 53))))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S002.holds0_0 1755 738 (by decide +kernel)) (Block.ok.add Edge20S002.holds0_1 (Block.ok.add Edge20S003.holds0_0 (Block.ok.part Edge20S003.holds0_1 0 53 (by decide +kernel)))))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part Edge20S001.data0_0 937 1555) (Block.add Edge20S001.data0_1 (Block.part Edge20S002.data0_0 0 1755)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S001.holds0_0 937 1555 (by decide +kernel)) (Block.ok.add Edge20S001.holds0_1 (Block.ok.part Edge20S002.holds0_0 0 1755 (by decide +kernel))))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.add Edge20S000.data0_0 (Block.add Edge20S000.data0_1 (Block.part Edge20S001.data0_0 0 937)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add Edge20S000.holds0_0 (Block.ok.add Edge20S000.holds0_1 (Block.ok.part Edge20S001.holds0_0 0 937 (by decide +kernel))))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_16 1456 2397) data19_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1456 2397 (by decide +kernel)) holds19_17)

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_14 2882 971) (Block.add data19_15 (Block.part data19_16 0 1456)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2882 971 (by decide +kernel)) (Block.ok.add holds19_15 (Block.ok.part holds19_16 0 1456 (by decide +kernel))))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_13 431 3422) (Block.part data19_14 0 2882))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 431 3422 (by decide +kernel)) (Block.ok.part holds19_14 0 2882 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_11 1852 2001) (Block.add data19_12 (Block.part data19_13 0 431)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1852 2001 (by decide +kernel)) (Block.ok.add holds19_12 (Block.ok.part holds19_13 0 431 (by decide +kernel))))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_9 3190 663) (Block.add data19_10 (Block.part data19_11 0 1852)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3190 663 (by decide +kernel)) (Block.ok.add holds19_10 (Block.ok.part holds19_11 0 1852 (by decide +kernel))))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_8 729 3124) (Block.part data19_9 0 3190))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 729 3124 (by decide +kernel)) (Block.ok.part holds19_9 0 3190 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_6 2044 1809) (Block.add data19_7 (Block.part data19_8 0 729)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2044 1809 (by decide +kernel)) (Block.ok.add holds19_7 (Block.ok.part holds19_8 0 729 (by decide +kernel))))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_4 3483 370) (Block.add data19_5 (Block.part data19_6 0 2044)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3483 370 (by decide +kernel)) (Block.ok.add holds19_5 (Block.ok.part holds19_6 0 2044 (by decide +kernel))))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_3 1081 2772) (Block.part data19_4 0 3483))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1081 2772 (by decide +kernel)) (Block.ok.part holds19_4 0 3483 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 2479 1374) (Block.add data19_2 (Block.part data19_3 0 1081)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2479 1374 (by decide +kernel)) (Block.ok.add holds19_2 (Block.ok.part holds19_3 0 1081 (by decide +kernel))))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 2479))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 2479 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_9 878 2901) data18_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 878 2901 (by decide +kernel)) holds18_10)

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_7 1578 2201) (Block.add data18_8 (Block.part data18_9 0 878)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1578 2201 (by decide +kernel)) (Block.ok.add holds18_8 (Block.ok.part holds18_9 0 878 (by decide +kernel))))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_5 2201 1578) (Block.add data18_6 (Block.part data18_7 0 1578)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2201 1578 (by decide +kernel)) (Block.ok.add holds18_6 (Block.ok.part holds18_7 0 1578 (by decide +kernel))))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_3 2782 997) (Block.add data18_4 (Block.part data18_5 0 2201)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2782 997 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 2201 (by decide +kernel))))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 3270 509) (Block.add data18_2 (Block.part data18_3 0 2782)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3270 509 (by decide +kernel)) (Block.ok.add holds18_2 (Block.ok.part holds18_3 0 2782 (by decide +kernel))))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 3270))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 3270 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_4 2271 1720) data17_5)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2271 1720 (by decide +kernel)) holds17_5)

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_3 598 3393) (Block.part data17_4 0 2271))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 598 3393 (by decide +kernel)) (Block.ok.part holds17_4 0 2271 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 2198 1793) (Block.add data17_2 (Block.part data17_3 0 598)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 2198 1793 (by decide +kernel)) (Block.ok.add holds17_2 (Block.ok.part holds17_3 0 598 (by decide +kernel))))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 2198))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 2198 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2816 807) data16_3)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2816 807 (by decide +kernel)) holds16_3)

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1716 1907) (Block.part data16_2 0 2816))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1716 1907 (by decide +kernel)) (Block.ok.part holds16_2 0 2816 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1716))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1716 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1864 1415) data15_2)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1864 1415 (by decide +kernel)) holds15_2)
