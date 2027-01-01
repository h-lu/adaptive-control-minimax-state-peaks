module

public import PeakReview.PlanarProof.FarRange.Part00
public import PeakReview.PlanarProof.FarRange.Part01
public import PeakReview.PlanarProof.FarRange.Part02
public import PeakReview.PlanarProof.FarRange.Part03
public import PeakReview.PlanarProof.FarRange.Part04
public import PeakReview.PlanarProof.FarRange.Part05
public import PeakReview.PlanarProof.FarRange.Part06
public import PeakReview.PlanarProof.FarRange.Part07
public import PeakReview.PlanarProof.FarRange.Part08
public import PeakReview.PlanarProof.FarRange.Part09
public import PeakReview.PlanarProof.FarRange.Part10
public import PeakReview.PlanarProof.FarRange.Part11
public import PeakReview.PlanarProof.FarRange.Part12

/-!
Join the checked subtrees covering all 58247 farrange leaves.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.FarRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_lllllllrrrlrlrr : ((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).l 0).r 1).r 1).r 0).l 3).r 3).l 2).r 4).r 4).ok :=
  Job.join _ 3 check_lllllllrrrlrlrrl check_lllllllrrrlrlrrr

theorem check_lllllllrrrlrlr : (((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).l 0).r 1).r 1).r 0).l 3).r 3).l 2).r 4).ok :=
  Job.join _ 4 check_lllllllrrrlrlrl check_lllllllrrrlrlrr

theorem check_lllllllrrrlrl : ((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).l 0).r 1).r 1).r 0).l 3).r 3).l 2).ok :=
  Job.join _ 4 check_lllllllrrrlrll check_lllllllrrrlrlr

theorem check_lllllllrrrlr : (((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).l 0).r 1).r 1).r 0).l 3).r 3).ok :=
  Job.join _ 2 check_lllllllrrrlrl check_lllllllrrrlrr

theorem check_lllllllrrrl : ((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).l 0).r 1).r 1).r 0).l 3).ok :=
  Job.join _ 3 check_lllllllrrrll check_lllllllrrrlr

theorem check_lllllllrrr : (((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).l 0).r 1).r 1).r 0).ok :=
  Job.join _ 3 check_lllllllrrrl check_lllllllrrrr

theorem check_lllllllrr : ((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).l 0).r 1).r 1).ok :=
  Job.join _ 0 check_lllllllrrl check_lllllllrrr

theorem check_lllllllr : (((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).l 0).r 1).ok :=
  Job.join _ 1 check_lllllllrl check_lllllllrr

theorem check_lllllll : ((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).l 0).ok :=
  Job.join _ 1 check_llllllll check_lllllllr

theorem check_llllllrrlrrlllll : (((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).l 4).l 1).ok :=
  Job.join _ 3 check_llllllrrlrrllllll check_llllllrrlrrlllllr

theorem check_llllllrrlrrllll : ((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).l 4).ok :=
  Job.join _ 1 check_llllllrrlrrlllll check_llllllrrlrrllllr

theorem check_llllllrrlrrlll : (((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).l 0).ok :=
  Job.join _ 4 check_llllllrrlrrllll check_llllllrrlrrlllr

theorem check_llllllrrlrrll : ((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).l 1).ok :=
  Job.join _ 0 check_llllllrrlrrlll check_llllllrrlrrllr

theorem check_llllllrrlrrlrl : (((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).r 1).l 0).ok :=
  Job.join _ 4 check_llllllrrlrrlrll check_llllllrrlrrlrlr

theorem check_llllllrrlrrlr : ((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).r 1).ok :=
  Job.join _ 0 check_llllllrrlrrlrl check_llllllrrlrrlrr

theorem check_llllllrrlrrl : (((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).ok :=
  Job.join _ 1 check_llllllrrlrrll check_llllllrrlrrlr

theorem check_llllllrrlrrrllr : ((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).ok :=
  Job.join _ 1 check_llllllrrlrrrllrl check_llllllrrlrrrllrr

theorem check_llllllrrlrrrll : (((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).ok :=
  Job.join _ 3 check_llllllrrlrrrlll check_llllllrrlrrrllr

theorem check_llllllrrlrrrl : ((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).ok :=
  Job.join _ 1 check_llllllrrlrrrll check_llllllrrlrrrlr

theorem check_llllllrrlrrr : (((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).ok :=
  Job.join _ 0 check_llllllrrlrrrl check_llllllrrlrrrr

theorem check_llllllrrlrr : ((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).ok :=
  Job.join _ 2 check_llllllrrlrrl check_llllllrrlrrr

theorem check_llllllrrlr : (((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).ok :=
  Job.join _ 4 check_llllllrrlrl check_llllllrrlrr

theorem check_llllllrrl : ((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).ok :=
  Job.join _ 3 check_llllllrrll check_llllllrrlr

theorem check_llllllrrrllrlllllr : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).r 4).ok :=
  Job.join _ 2 check_llllllrrrllrlllllrl check_llllllrrrllrlllllrr

theorem check_llllllrrrllrlllll : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).l 3).ok :=
  Job.join _ 4 check_llllllrrrllrllllll check_llllllrrrllrlllllr

theorem check_llllllrrrllrllll : (((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).l 0).ok :=
  Job.join _ 3 check_llllllrrrllrlllll check_llllllrrrllrllllr

theorem check_llllllrrrllrlll : ((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).l 3).ok :=
  Job.join _ 0 check_llllllrrrllrllll check_llllllrrrllrlllr

theorem check_llllllrrrllrll : (((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 1).ok :=
  Job.join _ 3 check_llllllrrrllrlll check_llllllrrrllrllr

theorem check_llllllrrrllrlrllrlll : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).r 1).l 3).l 0).r 4).l 1).l 3).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrlrllrllll check_llllllrrrllrlrllrlllr

theorem check_llllllrrrllrlrllrll : ((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).r 1).l 3).l 0).r 4).l 1).l 3).ok :=
  Job.join _ 0 check_llllllrrrllrlrllrlll check_llllllrrrllrlrllrllr

theorem check_llllllrrrllrlrllrl : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).r 1).l 3).l 0).r 4).l 1).ok :=
  Job.join _ 3 check_llllllrrrllrlrllrll check_llllllrrrllrlrllrlr

theorem check_llllllrrrllrlrllr : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).r 1).l 3).l 0).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrlrllrl check_llllllrrrllrlrllrr

theorem check_llllllrrrllrlrll : (((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).r 1).l 3).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrlrlll check_llllllrrrllrlrllr

theorem check_llllllrrrllrlrl : ((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).r 1).l 3).ok :=
  Job.join _ 0 check_llllllrrrllrlrll check_llllllrrrllrlrlr

theorem check_llllllrrrllrlr : (((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).r 1).ok :=
  Job.join _ 3 check_llllllrrrllrlrl check_llllllrrrllrlrr

theorem check_llllllrrrllrl : ((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).ok :=
  Job.join _ 1 check_llllllrrrllrll check_llllllrrrllrlr

theorem check_llllllrrrllr : (((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrl check_llllllrrrllrr

theorem check_llllllrrrll : ((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).ok :=
  Job.join _ 4 check_llllllrrrlll check_llllllrrrllr

theorem check_llllllrrrl : (((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).ok :=
  Job.join _ 3 check_llllllrrrll check_llllllrrrlr

theorem check_llllllrrrrlrlr : (((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).l 0).r 4).ok :=
  Job.join _ 1 check_llllllrrrrlrlrl check_llllllrrrrlrlrr

theorem check_llllllrrrrlrl : ((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).l 0).ok :=
  Job.join _ 4 check_llllllrrrrlrll check_llllllrrrrlrlr

theorem check_llllllrrrrlr : (((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).ok :=
  Job.join _ 0 check_llllllrrrrlrl check_llllllrrrrlrr

theorem check_llllllrrrrl : ((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).ok :=
  Job.join _ 4 check_llllllrrrrll check_llllllrrrrlr

theorem check_llllllrrrr : (((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).ok :=
  Job.join _ 3 check_llllllrrrrl check_llllllrrrrr

theorem check_llllllrrr : ((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).ok :=
  Job.join _ 1 check_llllllrrrl check_llllllrrrr

theorem check_llllllrr : (((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).ok :=
  Job.join _ 3 check_llllllrrl check_llllllrrr

theorem check_llllllr : ((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).ok :=
  Job.join _ 1 check_llllllrl check_llllllrr

theorem check_llllll : (((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).ok :=
  Job.join _ 0 check_lllllll check_llllllr

theorem check_lllllrrlrll : ((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).r 1).r 0).l 1).r 3).l 4).l 3).ok :=
  Job.join _ 1 check_lllllrrlrlll check_lllllrrlrllr

theorem check_lllllrrlrl : (((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).r 1).r 0).l 1).r 3).l 4).ok :=
  Job.join _ 3 check_lllllrrlrll check_lllllrrlrlr

theorem check_lllllrrlr : ((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).r 1).r 0).l 1).r 3).ok :=
  Job.join _ 4 check_lllllrrlrl check_lllllrrlrr

theorem check_lllllrrl : (((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).r 1).r 0).l 1).ok :=
  Job.join _ 3 check_lllllrrll check_lllllrrlr

theorem check_lllllrr : ((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).r 1).r 0).ok :=
  Job.join _ 1 check_lllllrrl check_lllllrrr

theorem check_lllllr : (((((((curveJob true).l 0).l 2).l 1).l 2).l 0).r 1).ok :=
  Job.join _ 0 check_lllllrl check_lllllrr

theorem check_lllll : ((((((curveJob true).l 0).l 2).l 1).l 2).l 0).ok :=
  Job.join _ 1 check_llllll check_lllllr

theorem check_llllr : ((((((curveJob true).l 0).l 2).l 1).l 2).r 0).ok :=
  Job.join _ 1 check_llllrl check_llllrr

theorem check_llll : (((((curveJob true).l 0).l 2).l 1).l 2).ok :=
  Job.join _ 0 check_lllll check_llllr

theorem check_lllrlrllrrrlrrl : ((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).r 1).r 0).r 3).l 3).r 1).r 2).l 4).ok :=
  Job.join _ 1 check_lllrlrllrrrlrrll check_lllrlrllrrrlrrlr

theorem check_lllrlrllrrrlrr : (((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).r 1).r 0).r 3).l 3).r 1).r 2).ok :=
  Job.join _ 4 check_lllrlrllrrrlrrl check_lllrlrllrrrlrrr

theorem check_lllrlrllrrrlr : ((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).r 1).r 0).r 3).l 3).r 1).ok :=
  Job.join _ 2 check_lllrlrllrrrlrl check_lllrlrllrrrlrr

theorem check_lllrlrllrrrl : (((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).r 1).r 0).r 3).l 3).ok :=
  Job.join _ 1 check_lllrlrllrrrll check_lllrlrllrrrlr

theorem check_lllrlrllrrr : ((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).r 1).r 0).r 3).ok :=
  Job.join _ 3 check_lllrlrllrrrl check_lllrlrllrrrr

theorem check_lllrlrllrr : (((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).r 1).r 0).ok :=
  Job.join _ 3 check_lllrlrllrrl check_lllrlrllrrr

theorem check_lllrlrllr : ((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).r 1).ok :=
  Job.join _ 0 check_lllrlrllrl check_lllrlrllrr

theorem check_lllrlrll : (((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).ok :=
  Job.join _ 1 check_lllrlrlll check_lllrlrllr

theorem check_lllrlrlrrrlrl : ((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).r 2).l 4).r 3).l 3).ok :=
  Job.join _ 1 check_lllrlrlrrrlrll check_lllrlrlrrrlrlr

theorem check_lllrlrlrrrlr : (((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).r 2).l 4).r 3).ok :=
  Job.join _ 3 check_lllrlrlrrrlrl check_lllrlrlrrrlrr

theorem check_lllrlrlrrrl : ((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).r 2).l 4).ok :=
  Job.join _ 3 check_lllrlrlrrrll check_lllrlrlrrrlr

theorem check_lllrlrlrrr : (((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).r 2).ok :=
  Job.join _ 4 check_lllrlrlrrrl check_lllrlrlrrrr

theorem check_lllrlrlrr : ((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).ok :=
  Job.join _ 2 check_lllrlrlrrl check_lllrlrlrrr

theorem check_lllrlrlr : (((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).ok :=
  Job.join _ 1 check_lllrlrlrl check_lllrlrlrr

theorem check_lllrlrl : ((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).ok :=
  Job.join _ 0 check_lllrlrll check_lllrlrlr

theorem check_lllrlr : (((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).ok :=
  Job.join _ 4 check_lllrlrl check_lllrlrr

theorem check_lllrl : ((((((curveJob true).l 0).l 2).l 1).r 2).l 0).ok :=
  Job.join _ 1 check_lllrll check_lllrlr

theorem check_lllr : (((((curveJob true).l 0).l 2).l 1).r 2).ok :=
  Job.join _ 0 check_lllrl check_lllrr

theorem check_lll : ((((curveJob true).l 0).l 2).l 1).ok :=
  Job.join _ 2 check_llll check_lllr

theorem check_llrlrllrlrllllll : (((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).l 0).l 4).l 3).l 1).ok :=
  Job.join _ 2 check_llrlrllrlrlllllll check_llrlrllrlrllllllr

theorem check_llrlrllrlrlllll : ((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).l 0).l 4).l 3).ok :=
  Job.join _ 1 check_llrlrllrlrllllll check_llrlrllrlrlllllr

theorem check_llrlrllrlrllll : (((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).l 0).l 4).ok :=
  Job.join _ 3 check_llrlrllrlrlllll check_llrlrllrlrllllr

theorem check_llrlrllrlrlll : ((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).l 0).ok :=
  Job.join _ 4 check_llrlrllrlrllll check_llrlrllrlrlllr

theorem check_llrlrllrlrll : (((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).ok :=
  Job.join _ 0 check_llrlrllrlrlll check_llrlrllrlrllr

theorem check_llrlrllrlrl : ((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).ok :=
  Job.join _ 2 check_llrlrllrlrll check_llrlrllrlrlr

theorem check_llrlrllrlr : (((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).ok :=
  Job.join _ 3 check_llrlrllrlrl check_llrlrllrlrr

theorem check_llrlrllrl : ((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).ok :=
  Job.join _ 3 check_llrlrllrll check_llrlrllrlr

theorem check_llrlrllr : (((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).ok :=
  Job.join _ 4 check_llrlrllrl check_llrlrllrr

theorem check_llrlrll : ((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).ok :=
  Job.join _ 0 check_llrlrlll check_llrlrllr

theorem check_llrlrl : (((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).ok :=
  Job.join _ 1 check_llrlrll check_llrlrlr

theorem check_llrlr : ((((((curveJob true).l 0).l 2).r 1).l 1).r 2).ok :=
  Job.join _ 0 check_llrlrl check_llrlrr

theorem check_llrl : (((((curveJob true).l 0).l 2).r 1).l 1).ok :=
  Job.join _ 2 check_llrll check_llrlr

theorem check_llr : ((((curveJob true).l 0).l 2).r 1).ok :=
  Job.join _ 1 check_llrl check_llrr

theorem check_ll : (((curveJob true).l 0).l 2).ok :=
  Job.join _ 1 check_lll check_llr

theorem check_l : ((curveJob true).l 0).ok :=
  Job.join _ 2 check_ll check_lr

theorem check_root : (curveJob true).ok :=
  Job.join _ 0 check_l check_r

end StatePeaks.Proof.PlanarProof.FarRangeTree
