module

public import PeakReview.PlanarProof.NearRange.Part00
public import PeakReview.PlanarProof.NearRange.Part01
public import PeakReview.PlanarProof.NearRange.Part02
public import PeakReview.PlanarProof.NearRange.Part03
public import PeakReview.PlanarProof.NearRange.Part04
public import PeakReview.PlanarProof.NearRange.Part05
public import PeakReview.PlanarProof.NearRange.Part06
public import PeakReview.PlanarProof.NearRange.Part07
public import PeakReview.PlanarProof.NearRange.Part08
public import PeakReview.PlanarProof.NearRange.Part09

/-!
Join the checked subtrees covering all 45992 nearrange leaves.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.NearRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrr : (((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrr : ((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlr : (((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrl : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrr : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrr : ((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrr : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllr : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrll : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrl : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlr : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).ok :=
  Job.join _ 3 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrl : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrr : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllr : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrll : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrrlrrrrlll check_llllllrrrllrllrllrrlrrllrrrlrrrrllr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrl : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrrrrll check_llllllrrrllrllrllrrlrrllrrrlrrrrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrr : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrllrrlrrllrrrlrrrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrr : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrllrrlrrllrrrlrrrl check_llllllrrrllrllrllrrlrrllrrrlrrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrr : (((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrrlrrl check_llllllrrrllrllrllrrlrrllrrrlrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlr : ((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrl check_llllllrrrllrllrllrrlrrllrrrlrr

theorem check_llllllrrrllrllrllrrlrrllrrrl : (((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrll check_llllllrrrllrllrllrrlrrllrrrlr

theorem check_llllllrrrllrllrllrrlrrllrrr : ((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrllrrrl check_llllllrrrllrllrllrrlrrllrrrr

theorem check_llllllrrrllrllrllrrlrrllrr : (((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrl check_llllllrrrllrllrllrrlrrllrrr

theorem check_llllllrrrllrllrllrrlrrllr : ((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrl check_llllllrrrllrllrllrrlrrllrr

theorem check_llllllrrrllrllrllrrlrrll : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrlll check_llllllrrrllrllrllrrlrrllr

theorem check_llllllrrrllrllrllrrlrrl : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).ok :=
  Job.join _ 3 check_llllllrrrllrllrllrrlrrll check_llllllrrrllrllrllrrlrrlr

theorem check_llllllrrrllrllrllrrlrr : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrl check_llllllrrrllrllrllrrlrrr

theorem check_llllllrrrllrllrllrrlr : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrl check_llllllrrrllrllrllrrlrr

theorem check_llllllrrrllrllrllrrl : (((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrll check_llllllrrrllrllrllrrlr

theorem check_llllllrrrllrllrllrr : ((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrl check_llllllrrrllrllrllrrr

theorem check_llllllrrrllrllrllr : (((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrl check_llllllrrrllrllrllrr

theorem check_llllllrrrllrllrll : ((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrlll check_llllllrrrllrllrllr

theorem check_llllllrrrllrllrl : (((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrll check_llllllrrrllrllrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllllr : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).l 0).l 3).r 4).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllllrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllll : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).l 0).l 3).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllllll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllll : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).l 0).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllll check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllll : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlll : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllll check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlr : (((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).l 3).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrl : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).l 3).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlr : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrl : ((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrr : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllr : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrll : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrlll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrl : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllr : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrll : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrllrrllrrlll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrl : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrllrrllrrll check_llllllrrrllrllrrlllrlrrllrrllrrllrrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrr : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrllrrllrrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllr : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrllrrllrl check_llllllrrrllrllrrlllrlrrllrrllrrllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrll : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrlll check_llllllrrrllrllrrlllrlrrllrrllrrllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrl : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrrll check_llllllrrrllrllrrlllrlrrllrrllrrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrlrrllrrr : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).r 1).r 0).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrrlrrllrrrl check_llllllrrrllrllrrlllrlrrllrrllrrrlrrllrrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrlrrllrr : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).r 1).r 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrrlrrllrrl check_llllllrrrllrllrrlllrlrrllrrllrrrlrrllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrlrrllr : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrrrlrrllrl check_llllllrrrllrllrrlllrlrrllrrllrrrlrrllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrlrrll : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrrlrrlll check_llllllrrrllrllrrlllrlrrllrrllrrrlrrllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrlrrl : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrllrrrlrrll check_llllllrrrllrllrrlllrlrrllrrllrrrlrrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrlrr : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrllrrrlrrl check_llllllrrrllrllrrlllrlrrllrrllrrrlrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrlr : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrllrrrlrl check_llllllrrrllrllrrlllrlrrllrrllrrrlrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrl : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrrll check_llllllrrrllrllrrlllrlrrllrrllrrrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrr : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrrrl check_llllllrrrllrllrrlllrlrrllrrllrrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrr : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrl check_llllllrrrllrllrrlllrlrrllrrllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllr : (((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrl check_llllllrrrllrllrrlllrlrrllrrllrr

theorem check_llllllrrrllrllrrlllrlrrllrrll : ((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrlll check_llllllrrrllrllrrlllrlrrllrrllr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrr : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrlrrrrl check_llllllrrrllrllrrlllrlrrllrrlrrrrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrr : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrlrrrl check_llllllrrrllrllrrlllrlrrllrrlrrrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrr : (((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrlrrl check_llllllrrrllrllrrlllrlrrllrrlrrr

theorem check_llllllrrrllrllrrlllrlrrllrrlr : ((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrlrl check_llllllrrrllrllrrlllrlrrllrrlrr

theorem check_llllllrrrllrllrrlllrlrrllrrl : (((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrll check_llllllrrrllrllrrlllrlrrllrrlr

theorem check_llllllrrrllrllrrlllrlrrllrr : ((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrl check_llllllrrrllrllrrlllrlrrllrrr

theorem check_llllllrrrllrllrrlllrlrrllr : (((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrl check_llllllrrrllrllrrlllrlrrllrr

theorem check_llllllrrrllrllrrlllrlrrll : ((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrlll check_llllllrrrllrllrrlllrlrrllr

theorem check_llllllrrrllrllrrlllrlrrlrrrlrrrrlll : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).r 4).r 3).l 3).l 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrlrrrlrrrrllll check_llllllrrrllrllrrlllrlrrlrrrlrrrrlllr

theorem check_llllllrrrllrllrrlllrlrrlrrrlrrrrll : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).r 4).r 3).l 3).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrlrrrlrrrrlll check_llllllrrrllrllrrlllrlrrlrrrlrrrrllr

theorem check_llllllrrrllrllrrlllrlrrlrrrlrrrrl : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).r 4).r 3).l 3).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrlrrrlrrrrll check_llllllrrrllrllrrlllrlrrlrrrlrrrrlr

theorem check_llllllrrrllrllrrlllrlrrlrrrlrrrr : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).r 4).r 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrlrrrlrrrrl check_llllllrrrllrllrrlllrlrrlrrrlrrrrr

theorem check_llllllrrrllrllrrlllrlrrlrrrlrrr : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).r 4).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrlrrrlrrrl check_llllllrrrllrllrrlllrlrrlrrrlrrrr

theorem check_llllllrrrllrllrrlllrlrrlrrrlrr : (((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrlrrrlrrl check_llllllrrrllrllrrlllrlrrlrrrlrrr

theorem check_llllllrrrllrllrrlllrlrrlrrrlr : ((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrlrrrlrl check_llllllrrrllrllrrlllrlrrlrrrlrr

theorem check_llllllrrrllrllrrlllrlrrlrrrl : (((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrlrrrll check_llllllrrrllrllrrlllrlrrlrrrlr

theorem check_llllllrrrllrllrrlllrlrrlrrr : ((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrlrrrl check_llllllrrrllrllrrlllrlrrlrrrr

theorem check_llllllrrrllrllrrlllrlrrlrr : (((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrlrrl check_llllllrrrllrllrrlllrlrrlrrr

theorem check_llllllrrrllrllrrlllrlrrlr : ((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrlrl check_llllllrrrllrllrrlllrlrrlrr

theorem check_llllllrrrllrllrrlllrlrrl : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrll check_llllllrrrllrllrrlllrlrrlr

theorem check_llllllrrrllrllrrlllrlrr : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrl check_llllllrrrllrllrrlllrlrrr

theorem check_llllllrrrllrllrrlllrlr : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrl check_llllllrrrllrllrrlllrlrr

theorem check_llllllrrrllrllrrlllrl : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrll check_llllllrrrllrllrrlllrlr

theorem check_llllllrrrllrllrrlllr : (((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrl check_llllllrrrllrllrrlllrr

theorem check_llllllrrrllrllrrlll : ((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).ok :=
  Job.join _ 2 check_llllllrrrllrllrrllll check_llllllrrrllrllrrlllr

theorem check_llllllrrrllrllrrll : (((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlll check_llllllrrrllrllrrllr

theorem check_llllllrrrllrllrrl : ((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrrll check_llllllrrrllrllrrlr

theorem check_llllllrrrllrllrr : (((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrl check_llllllrrrllrllrrr

theorem check_llllllrrrllrllr : ((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrllrl check_llllllrrrllrllrr

theorem check_llllllrrrllrll : (((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).ok :=
  Job.join _ 4 check_llllllrrrllrlll check_llllllrrrllrllr

theorem check_llllllrrrllrl : ((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).ok :=
  Job.join _ 3 check_llllllrrrllrll check_llllllrrrllrlr

theorem check_llllllrrrllr : (((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrl check_llllllrrrllrr

theorem check_llllllrrrll : ((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).ok :=
  Job.join _ 4 check_llllllrrrlll check_llllllrrrllr

theorem check_llllllrrrl : (((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).ok :=
  Job.join _ 3 check_llllllrrrll check_llllllrrrlr

theorem check_llllllrrrrlrlllr : (((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).l 0).l 1).l 3).r 0).ok :=
  Job.join _ 4 check_llllllrrrrlrlllrl check_llllllrrrrlrlllrr

theorem check_llllllrrrrlrlll : ((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).l 0).l 1).l 3).ok :=
  Job.join _ 0 check_llllllrrrrlrllll check_llllllrrrrlrlllr

theorem check_llllllrrrrlrll : (((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).l 0).l 1).ok :=
  Job.join _ 3 check_llllllrrrrlrlll check_llllllrrrrlrllr

theorem check_llllllrrrrlrl : ((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).l 0).ok :=
  Job.join _ 1 check_llllllrrrrlrll check_llllllrrrrlrlr

theorem check_llllllrrrrlr : (((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).ok :=
  Job.join _ 0 check_llllllrrrrlrl check_llllllrrrrlrr

theorem check_llllllrrrrl : ((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).ok :=
  Job.join _ 4 check_llllllrrrrll check_llllllrrrrlr

theorem check_llllllrrrr : (((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).ok :=
  Job.join _ 3 check_llllllrrrrl check_llllllrrrrr

theorem check_llllllrrr : ((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).ok :=
  Job.join _ 1 check_llllllrrrl check_llllllrrrr

theorem check_llllllrr : (((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).ok :=
  Job.join _ 3 check_llllllrrl check_llllllrrr

theorem check_llllllr : ((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).ok :=
  Job.join _ 1 check_llllllrl check_llllllrr

theorem check_llllll : (((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).ok :=
  Job.join _ 0 check_lllllll check_llllllr

theorem check_lllll : ((((((curveJob false).l 0).l 2).l 1).l 2).l 0).ok :=
  Job.join _ 1 check_llllll check_lllllr

theorem check_llll : (((((curveJob false).l 0).l 2).l 1).l 2).ok :=
  Job.join _ 0 check_lllll check_llllr

theorem check_lllrlrllr : ((((((((((curveJob false).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).r 1).ok :=
  Job.join _ 0 check_lllrlrllrl check_lllrlrllrr

theorem check_lllrlrll : (((((((((curveJob false).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).ok :=
  Job.join _ 1 check_lllrlrlll check_lllrlrllr

theorem check_lllrlrl : ((((((((curveJob false).l 0).l 2).l 1).r 2).l 0).r 1).l 4).ok :=
  Job.join _ 0 check_lllrlrll check_lllrlrlr

theorem check_lllrlr : (((((((curveJob false).l 0).l 2).l 1).r 2).l 0).r 1).ok :=
  Job.join _ 4 check_lllrlrl check_lllrlrr

theorem check_lllrl : ((((((curveJob false).l 0).l 2).l 1).r 2).l 0).ok :=
  Job.join _ 1 check_lllrll check_lllrlr

theorem check_lllr : (((((curveJob false).l 0).l 2).l 1).r 2).ok :=
  Job.join _ 0 check_lllrl check_lllrr

theorem check_lll : ((((curveJob false).l 0).l 2).l 1).ok :=
  Job.join _ 2 check_llll check_lllr

theorem check_ll : (((curveJob false).l 0).l 2).ok :=
  Job.join _ 1 check_lll check_llr

theorem check_l : ((curveJob false).l 0).ok :=
  Job.join _ 2 check_ll check_lr

theorem check_root : (curveJob false).ok :=
  Job.join _ 0 check_l check_r

end StatePeaks.Proof.PlanarProof.NearRangeTree
