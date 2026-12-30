module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S031S003.Data

/-! Terminal root 16. The kernel checks every transition on 81,514 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 229 295)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 229 295 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 229)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 229 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_1 2694 1276)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 2694 1276 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_1 1465 1229)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1465 1229 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_1 264 1201)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 264 1201 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_0 3300 669) (Block.part data2_1 0 264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3300 669 (by decide +kernel)) (Block.ok.part holds2_1 0 264 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_0 2418 882)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 2418 882 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_0 1776 642)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1776 642 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 998 778)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 998 778 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 998)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 998 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_7 990 2934)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 990 2934 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_6 2065 1858) (Block.part data1_7 0 990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2065 1858 (by decide +kernel)) (Block.ok.part holds1_7 0 990 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_5 3013 911) (Block.part data1_6 0 2065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3013 911 (by decide +kernel)) (Block.ok.part holds1_6 0 2065 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 3900 23) (Block.part data1_5 0 3013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3900 23 (by decide +kernel)) (Block.ok.part holds1_5 0 3013 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.part data1_4 896 3004)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 896 3004 (by decide +kernel))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 1906 2017) (Block.part data1_4 0 896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1906 2017 (by decide +kernel)) (Block.ok.part holds1_4 0 896 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 3024 900) (Block.part data1_3 0 1906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3024 900 (by decide +kernel)) (Block.ok.part holds1_3 0 1906 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.part data1_2 188 2836)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 188 2836 (by decide +kernel))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1271 2652) (Block.part data1_2 0 188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1271 2652 (by decide +kernel)) (Block.ok.part holds1_2 0 188 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2695 1228) (Block.part data1_1 0 1271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2695 1228 (by decide +kernel)) (Block.ok.part holds1_1 0 1271 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2695)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2695 (by decide +kernel))
