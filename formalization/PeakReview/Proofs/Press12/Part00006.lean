module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Press12.Data

/-! Terminal root 12. The kernel checks every transition on 166,688 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 12 := .inl (by decide)

theorem holds50_0 : Block.ok 12 data50_0 :=
  Block.pass (b := Block.empty) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds49_0 : Block.ok 12 data49_0 :=
  Block.pass (b := data50_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds50_0

theorem holds48_0 : Block.ok 12 data48_0 :=
  Block.pass (b := data49_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds49_0

theorem holds47_1 : Block.ok 12 data47_1 :=
  Block.pass (b := (Block.part data48_0 721 739)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds48_0 721 739 (by decide +kernel))

theorem holds47_0 : Block.ok 12 data47_0 :=
  Block.pass (b := (Block.part data48_0 0 721)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds48_0 0 721 (by decide +kernel))

theorem holds46_4 : Block.ok 12 data46_4 :=
  Block.pass (b := (Block.part data47_1 2311 1750)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_1 2311 1750 (by decide +kernel))

theorem holds46_3 : Block.ok 12 data46_3 :=
  Block.pass (b := (Block.part data47_1 1223 1088)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_1 1223 1088 (by decide +kernel))

theorem holds46_2 : Block.ok 12 data46_2 :=
  Block.pass (b := (Block.add (Block.part data47_0 3356 705) (Block.part data47_1 0 1223))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds47_0 3356 705 (by decide +kernel)) (Block.ok.part holds47_1 0 1223 (by decide +kernel)))

theorem holds46_1 : Block.ok 12 data46_1 :=
  Block.pass (b := (Block.part data47_0 1583 1773)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_0 1583 1773 (by decide +kernel))

theorem holds46_0 : Block.ok 12 data46_0 :=
  Block.pass (b := (Block.part data47_0 0 1583)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_0 0 1583 (by decide +kernel))

theorem holds45_6 : Block.ok 12 data45_6 :=
  Block.pass (b := (Block.part data46_4 748 2691)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_4 748 2691 (by decide +kernel))

theorem holds45_5 : Block.ok 12 data45_5 :=
  Block.pass (b := (Block.add (Block.part data46_3 2068 1371) (Block.part data46_4 0 748))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_3 2068 1371 (by decide +kernel)) (Block.ok.part holds46_4 0 748 (by decide +kernel)))

theorem holds45_4 : Block.ok 12 data45_4 :=
  Block.pass (b := (Block.add (Block.part data46_2 3287 151) (Block.part data46_3 0 2068))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_2 3287 151 (by decide +kernel)) (Block.ok.part holds46_3 0 2068 (by decide +kernel)))

theorem holds45_3 : Block.ok 12 data45_3 :=
  Block.pass (b := (Block.part data46_2 82 3205)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_2 82 3205 (by decide +kernel))

theorem holds45_2 : Block.ok 12 data45_2 :=
  Block.pass (b := (Block.add (Block.part data46_1 1249 2190) (Block.part data46_2 0 82))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_1 1249 2190 (by decide +kernel)) (Block.ok.part holds46_2 0 82 (by decide +kernel)))

theorem holds45_1 : Block.ok 12 data45_1 :=
  Block.pass (b := (Block.add (Block.part data46_0 2255 1183) (Block.part data46_1 0 1249))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_0 2255 1183 (by decide +kernel)) (Block.ok.part holds46_1 0 1249 (by decide +kernel)))

theorem holds45_0 : Block.ok 12 data45_0 :=
  Block.pass (b := (Block.part data46_0 0 2255)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_0 0 2255 (by decide +kernel))

theorem holds44_10 : Block.ok 12 data44_10 :=
  Block.pass (b := (Block.part data45_6 1709 2111)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_6 1709 2111 (by decide +kernel))

theorem holds44_9 : Block.ok 12 data44_9 :=
  Block.pass (b := (Block.add (Block.part data45_5 2901 919) (Block.part data45_6 0 1709))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_5 2901 919 (by decide +kernel)) (Block.ok.part holds45_6 0 1709 (by decide +kernel)))

theorem holds44_8 : Block.ok 12 data44_8 :=
  Block.pass (b := (Block.part data45_5 155 2746)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_5 155 2746 (by decide +kernel))

theorem holds44_7 : Block.ok 12 data44_7 :=
  Block.pass (b := (Block.add (Block.part data45_4 1741 2079) (Block.part data45_5 0 155))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_4 1741 2079 (by decide +kernel)) (Block.ok.part holds45_5 0 155 (by decide +kernel)))

theorem holds44_6 : Block.ok 12 data44_6 :=
  Block.pass (b := (Block.add (Block.part data45_3 2697 1122) (Block.part data45_4 0 1741))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_3 2697 1122 (by decide +kernel)) (Block.ok.part holds45_4 0 1741 (by decide +kernel)))

theorem holds44_5 : Block.ok 12 data44_5 :=
  Block.pass (b := (Block.add (Block.part data45_2 3633 187) (Block.part data45_3 0 2697))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_2 3633 187 (by decide +kernel)) (Block.ok.part holds45_3 0 2697 (by decide +kernel)))

theorem holds44_4 : Block.ok 12 data44_4 :=
  Block.pass (b := (Block.part data45_2 1529 2104)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_2 1529 2104 (by decide +kernel))

theorem holds44_3 : Block.ok 12 data44_3 :=
  Block.pass (b := (Block.add (Block.part data45_1 3130 690) (Block.part data45_2 0 1529))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_1 3130 690 (by decide +kernel)) (Block.ok.part holds45_2 0 1529 (by decide +kernel)))

theorem holds44_2 : Block.ok 12 data44_2 :=
  Block.pass (b := (Block.part data45_1 140 2990)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_1 140 2990 (by decide +kernel))

theorem holds44_1 : Block.ok 12 data44_1 :=
  Block.pass (b := (Block.add (Block.part data45_0 1732 2087) (Block.part data45_1 0 140))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_0 1732 2087 (by decide +kernel)) (Block.ok.part holds45_1 0 140 (by decide +kernel)))

theorem holds44_0 : Block.ok 12 data44_0 :=
  Block.pass (b := (Block.part data45_0 0 1732)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_0 0 1732 (by decide +kernel))

theorem holds43_18 : Block.ok 12 data43_18 :=
  Block.pass (b := (Block.part data44_10 2916 1141)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_10 2916 1141 (by decide +kernel))

theorem holds43_17 : Block.ok 12 data43_17 :=
  Block.pass (b := (Block.part data44_10 1142 1774)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_10 1142 1774 (by decide +kernel))

theorem holds43_16 : Block.ok 12 data43_16 :=
  Block.pass (b := (Block.add (Block.part data44_9 2468 1589) (Block.part data44_10 0 1142))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_9 2468 1589 (by decide +kernel)) (Block.ok.part holds44_10 0 1142 (by decide +kernel)))

theorem holds43_15 : Block.ok 12 data43_15 :=
  Block.pass (b := (Block.part data44_9 49 2419)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_9 49 2419 (by decide +kernel))

theorem holds43_14 : Block.ok 12 data43_14 :=
  Block.pass (b := (Block.add (Block.part data44_8 1748 2308) (Block.part data44_9 0 49))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_8 1748 2308 (by decide +kernel)) (Block.ok.part holds44_9 0 49 (by decide +kernel)))

theorem holds43_13 : Block.ok 12 data43_13 :=
  Block.pass (b := (Block.add (Block.part data44_7 3520 537) (Block.part data44_8 0 1748))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_7 3520 537 (by decide +kernel)) (Block.ok.part holds44_8 0 1748 (by decide +kernel)))

theorem holds43_12 : Block.ok 12 data43_12 :=
  Block.pass (b := (Block.part data44_7 1861 1659)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_7 1861 1659 (by decide +kernel))

theorem holds43_11 : Block.ok 12 data43_11 :=
  Block.pass (b := (Block.add (Block.part data44_6 3361 696) (Block.part data44_7 0 1861))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_6 3361 696 (by decide +kernel)) (Block.ok.part holds44_7 0 1861 (by decide +kernel)))

theorem holds43_10 : Block.ok 12 data43_10 :=
  Block.pass (b := (Block.part data44_6 1153 2208)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_6 1153 2208 (by decide +kernel))

theorem holds43_9 : Block.ok 12 data43_9 :=
  Block.pass (b := (Block.add (Block.part data44_5 2181 1875) (Block.part data44_6 0 1153))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_5 2181 1875 (by decide +kernel)) (Block.ok.part holds44_6 0 1153 (by decide +kernel)))

theorem holds43_8 : Block.ok 12 data43_8 :=
  Block.pass (b := (Block.add (Block.part data44_4 3523 534) (Block.part data44_5 0 2181))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_4 3523 534 (by decide +kernel)) (Block.ok.part holds44_5 0 2181 (by decide +kernel)))

theorem holds43_7 : Block.ok 12 data43_7 :=
  Block.pass (b := (Block.part data44_4 952 2571)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_4 952 2571 (by decide +kernel))

theorem holds43_6 : Block.ok 12 data43_6 :=
  Block.pass (b := (Block.add (Block.part data44_3 2880 1177) (Block.part data44_4 0 952))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_3 2880 1177 (by decide +kernel)) (Block.ok.part holds44_4 0 952 (by decide +kernel)))

theorem holds43_5 : Block.ok 12 data43_5 :=
  Block.pass (b := (Block.part data44_3 193 2687)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_3 193 2687 (by decide +kernel))

theorem holds43_4 : Block.ok 12 data43_4 :=
  Block.pass (b := (Block.add (Block.part data44_2 1657 2399) (Block.part data44_3 0 193))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_2 1657 2399 (by decide +kernel)) (Block.ok.part holds44_3 0 193 (by decide +kernel)))

theorem holds43_3 : Block.ok 12 data43_3 :=
  Block.pass (b := (Block.add (Block.part data44_1 2984 1073) (Block.part data44_2 0 1657))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds44_1 2984 1073 (by decide +kernel)) (Block.ok.part holds44_2 0 1657 (by decide +kernel)))

theorem holds43_2 : Block.ok 12 data43_2 :=
  Block.pass (b := (Block.part data44_1 378 2606)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_1 378 2606 (by decide +kernel))
