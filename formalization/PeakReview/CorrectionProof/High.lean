module

public import PeakReview.CorrectionProof.High.Part00
public import PeakReview.CorrectionProof.High.Part01
public import PeakReview.CorrectionProof.High.Part02
public import PeakReview.CorrectionProof.High.Part03
public import PeakReview.CorrectionProof.High.Part04
public import PeakReview.CorrectionProof.High.Part05
public import PeakReview.CorrectionProof.High.Part06
public import PeakReview.CorrectionProof.High.Part07
public import PeakReview.CorrectionProof.High.Part08
public import PeakReview.CorrectionProof.High.Part09
public import PeakReview.CorrectionProof.High.Part10
public import PeakReview.CorrectionProof.High.Part11
public import PeakReview.CorrectionProof.High.Part12
public import PeakReview.CorrectionProof.High.Part13
public import PeakReview.CorrectionProof.High.Part14
public import PeakReview.CorrectionProof.High.Part15

/-!
Join the checked subtrees covering all 73178 high leaves.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.CorrectionProof.HighTree

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_lrrlrrrrrrlrlrlrrrlrl : (((((((((((((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).l 1).r 2).l 3).r 3).l 0).r 1).r 3).r 0).l 2).r 2).l 1).ok :=
  Job.join _ 3 check_lrrlrrrrrrlrlrlrrrlrll check_lrrlrrrrrrlrlrlrrrlrlr

theorem check_lrrlrrrrrrlrlrlrrrlr : ((((((((((((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).l 1).r 2).l 3).r 3).l 0).r 1).r 3).r 0).l 2).r 2).ok :=
  Job.join _ 1 check_lrrlrrrrrrlrlrlrrrlrl check_lrrlrrrrrrlrlrlrrrlrr

theorem check_lrrlrrrrrrlrlrlrrrl : (((((((((((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).l 1).r 2).l 3).r 3).l 0).r 1).r 3).r 0).l 2).ok :=
  Job.join _ 2 check_lrrlrrrrrrlrlrlrrrll check_lrrlrrrrrrlrlrlrrrlr

theorem check_lrrlrrrrrrlrlrlrrr : ((((((((((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).l 1).r 2).l 3).r 3).l 0).r 1).r 3).r 0).ok :=
  Job.join _ 2 check_lrrlrrrrrrlrlrlrrrl check_lrrlrrrrrrlrlrlrrrr

theorem check_lrrlrrrrrrlrlrlrr : (((((((((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).l 1).r 2).l 3).r 3).l 0).r 1).r 3).ok :=
  Job.join _ 0 check_lrrlrrrrrrlrlrlrrl check_lrrlrrrrrrlrlrlrrr

theorem check_lrrlrrrrrrlrlrlr : ((((((((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).l 1).r 2).l 3).r 3).l 0).r 1).ok :=
  Job.join _ 3 check_lrrlrrrrrrlrlrlrl check_lrrlrrrrrrlrlrlrr

theorem check_lrrlrrrrrrlrlrl : (((((((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).l 1).r 2).l 3).r 3).l 0).ok :=
  Job.join _ 1 check_lrrlrrrrrrlrlrll check_lrrlrrrrrrlrlrlr

theorem check_lrrlrrrrrrlrlr : ((((((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).l 1).r 2).l 3).r 3).ok :=
  Job.join _ 0 check_lrrlrrrrrrlrlrl check_lrrlrrrrrrlrlrr

theorem check_lrrlrrrrrrlrl : (((((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).l 1).r 2).l 3).ok :=
  Job.join _ 3 check_lrrlrrrrrrlrll check_lrrlrrrrrrlrlr

theorem check_lrrlrrrrrrlr : ((((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).l 1).r 2).ok :=
  Job.join _ 3 check_lrrlrrrrrrlrl check_lrrlrrrrrrlrr

theorem check_lrrlrrrrrrl : (((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).l 1).ok :=
  Job.join _ 2 check_lrrlrrrrrrll check_lrrlrrrrrrlr

theorem check_lrrlrrrrrrr : (((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).r 1).ok :=
  Job.join _ 3 check_lrrlrrrrrrrl check_lrrlrrrrrrrr

theorem check_lrrlrrrrrr : ((((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).r 0).ok :=
  Job.join _ 1 check_lrrlrrrrrrl check_lrrlrrrrrrr

theorem check_lrrlrrrrr : (((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).r 1).ok :=
  Job.join _ 0 check_lrrlrrrrrl check_lrrlrrrrrr

theorem check_lrrlrrrr : ((((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).r 2).ok :=
  Job.join _ 1 check_lrrlrrrrl check_lrrlrrrrr

theorem check_lrrlrrr : (((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).r 1).ok :=
  Job.join _ 2 check_lrrlrrrl check_lrrlrrrr

theorem check_lrrlrr : ((((((upperJob.l 1).r 0).r 1).l 2).r 2).r 0).ok :=
  Job.join _ 1 check_lrrlrrl check_lrrlrrr

theorem check_lrrlr : (((((upperJob.l 1).r 0).r 1).l 2).r 2).ok :=
  Job.join _ 0 check_lrrlrl check_lrrlrr

theorem check_lrrl : ((((upperJob.l 1).r 0).r 1).l 2).ok :=
  Job.join _ 2 check_lrrll check_lrrlr

theorem check_lrr : (((upperJob.l 1).r 0).r 1).ok :=
  Job.join _ 2 check_lrrl check_lrrr

theorem check_lr : ((upperJob.l 1).r 0).ok :=
  Job.join _ 1 check_lrl check_lrr

theorem check_l : (upperJob.l 1).ok :=
  Job.join _ 0 check_ll check_lr

theorem check_rrlllrlrlrrlrlrrrlrrlrlrl : (((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).l 0).r 2).r 1).l 3).r 0).l 1).r 2).l 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrlrrrlrrlrlrll check_rrlllrlrlrrlrlrrrlrrlrlrlr

theorem check_rrlllrlrlrrlrlrrrlrrlrlr : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).l 0).r 2).r 1).l 3).r 0).l 1).r 2).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrlrrrlrrlrlrl check_rrlllrlrlrrlrlrrrlrrlrlrr

theorem check_rrlllrlrlrrlrlrrrlrrlrl : (((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).l 0).r 2).r 1).l 3).r 0).l 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrlrrrlrrlrll check_rrlllrlrlrrlrlrrrlrrlrlr

theorem check_rrlllrlrlrrlrlrrrlrrlr : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).l 0).r 2).r 1).l 3).r 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrlrrrlrrlrl check_rrlllrlrlrrlrlrrrlrrlrr

theorem check_rrlllrlrlrrlrlrrrlrrl : (((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).l 0).r 2).r 1).l 3).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrlrrrlrrll check_rrlllrlrlrrlrlrrrlrrlr

theorem check_rrlllrlrlrrlrlrrrlrr : ((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).l 0).r 2).r 1).ok :=
  Job.join _ 3 check_rrlllrlrlrrlrlrrrlrrl check_rrlllrlrlrrlrlrrrlrrr

theorem check_rrlllrlrlrrlrlrrrlr : (((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).l 0).r 2).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrlrrrlrl check_rrlllrlrlrrlrlrrrlrr

theorem check_rrlllrlrlrrlrlrrrl : ((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).l 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrlrrrll check_rrlllrlrlrrlrlrrrlr

theorem check_rrlllrlrlrrlrlrrrrlrllrrll : ((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).l 0).r 2).r 1).l 0).l 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrlrrrrlrllrrlll check_rrlllrlrlrrlrlrrrrlrllrrllr

theorem check_rrlllrlrlrrlrlrrrrlrllrrl : (((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).l 0).r 2).r 1).l 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrlrrrrlrllrrll check_rrlllrlrlrrlrlrrrrlrllrrlr

theorem check_rrlllrlrlrrlrlrrrrlrllrr : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).l 0).r 2).r 1).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrlrrrrlrllrrl check_rrlllrlrlrrlrlrrrrlrllrrr

theorem check_rrlllrlrlrrlrlrrrrlrllr : (((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).l 0).r 2).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrlrrrrlrllrl check_rrlllrlrlrrlrlrrrrlrllrr

theorem check_rrlllrlrlrrlrlrrrrlrll : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).l 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrlrrrrlrlll check_rrlllrlrlrrlrlrrrrlrllr

theorem check_rrlllrlrlrrlrlrrrrlrlrrlrllrrll : (((((((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).r 0).r 1).l 0).r 1).l 2).l 2).r 0).r 1).l 2).l 3).ok :=
  Job.join _ 3 check_rrlllrlrlrrlrlrrrrlrlrrlrllrrlll check_rrlllrlrlrrlrlrrrrlrlrrlrllrrllr

theorem check_rrlllrlrlrrlrlrrrrlrlrrlrllrrl : ((((((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).r 0).r 1).l 0).r 1).l 2).l 2).r 0).r 1).l 2).ok :=
  Job.join _ 3 check_rrlllrlrlrrlrlrrrrlrlrrlrllrrll check_rrlllrlrlrrlrlrrrrlrlrrlrllrrlr

theorem check_rrlllrlrlrrlrlrrrrlrlrrlrllrr : (((((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).r 0).r 1).l 0).r 1).l 2).l 2).r 0).r 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrlrrrrlrlrrlrllrrl check_rrlllrlrlrrlrlrrrrlrlrrlrllrrr

theorem check_rrlllrlrlrrlrlrrrrlrlrrlrllr : ((((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).r 0).r 1).l 0).r 1).l 2).l 2).r 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrlrrrrlrlrrlrllrl check_rrlllrlrlrrlrlrrrrlrlrrlrllrr

theorem check_rrlllrlrlrrlrlrrrrlrlrrlrll : (((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).r 0).r 1).l 0).r 1).l 2).l 2).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrlrrrrlrlrrlrlll check_rrlllrlrlrrlrlrrrrlrlrrlrllr

theorem check_rrlllrlrlrrlrlrrrrlrlrrlrl : ((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).r 0).r 1).l 0).r 1).l 2).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrlrrrrlrlrrlrll check_rrlllrlrlrrlrlrrrrlrlrrlrlr

theorem check_rrlllrlrlrrlrlrrrrlrlrrlr : (((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).r 0).r 1).l 0).r 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrlrrrrlrlrrlrl check_rrlllrlrlrrlrlrrrrlrlrrlrr

theorem check_rrlllrlrlrrlrlrrrrlrlrrl : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).r 0).r 1).l 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrlrrrrlrlrrll check_rrlllrlrlrrlrlrrrrlrlrrlr

theorem check_rrlllrlrlrrlrlrrrrlrlrr : (((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).r 0).r 1).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrlrrrrlrlrrl check_rrlllrlrlrrlrlrrrrlrlrrr

theorem check_rrlllrlrlrrlrlrrrrlrlr : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).r 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrlrrrrlrlrl check_rrlllrlrlrrlrlrrrrlrlrr

theorem check_rrlllrlrlrrlrlrrrrlrl : (((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).l 3).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrlrrrrlrll check_rrlllrlrlrrlrlrrrrlrlr

theorem check_rrlllrlrlrrlrlrrrrlr : ((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).r 1).ok :=
  Job.join _ 3 check_rrlllrlrlrrlrlrrrrlrl check_rrlllrlrlrrlrlrrrrlrr

theorem check_rrlllrlrlrrlrlrrrrl : (((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).l 2).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrlrrrrll check_rrlllrlrlrrlrlrrrrlr

theorem check_rrlllrlrlrrlrlrrrr : ((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).r 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrlrrrrl check_rrlllrlrlrrlrlrrrrr

theorem check_rrlllrlrlrrlrlrrr : (((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).r 1).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrlrrrl check_rrlllrlrlrrlrlrrrr

theorem check_rrlllrlrlrrlrlrr : ((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).r 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrlrrl check_rrlllrlrlrrlrlrrr

theorem check_rrlllrlrlrrlrlr : (((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).r 2).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrlrl check_rrlllrlrlrrlrlrr

theorem check_rrlllrlrlrrlrl : ((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).l 2).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrll check_rrlllrlrlrrlrlr

theorem check_rrlllrlrlrrlrrllrrlrrl : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).l 1).r 2).r 0).l 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrllrrlrrll check_rrlllrlrlrrlrrllrrlrrlr

theorem check_rrlllrlrlrrlrrllrrlrr : (((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).l 1).r 2).r 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrllrrlrrl check_rrlllrlrlrrlrrllrrlrrr

theorem check_rrlllrlrlrrlrrllrrlr : ((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).l 1).r 2).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrllrrlrl check_rrlllrlrlrrlrrllrrlrr

theorem check_rrlllrlrlrrlrrllrrl : (((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).l 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrllrrll check_rrlllrlrlrrlrrllrrlr

theorem check_rrlllrlrlrrlrrllrrrrlrlr : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).r 1).r 2).l 0).r 2).l 1).r 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrllrrrrlrlrl check_rrlllrlrlrrlrrllrrrrlrlrr

theorem check_rrlllrlrlrrlrrllrrrrlrl : (((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).r 1).r 2).l 0).r 2).l 1).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrllrrrrlrll check_rrlllrlrlrrlrrllrrrrlrlr

theorem check_rrlllrlrlrrlrrllrrrrlr : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).r 1).r 2).l 0).r 2).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrllrrrrlrl check_rrlllrlrlrrlrrllrrrrlrr

theorem check_rrlllrlrlrrlrrllrrrrl : (((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).r 1).r 2).l 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrllrrrrll check_rrlllrlrlrrlrrllrrrrlr

theorem check_rrlllrlrlrrlrrllrrrrrrl : (((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).r 1).r 2).r 0).r 1).l 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrllrrrrrrll check_rrlllrlrlrrlrrllrrrrrrlr

theorem check_rrlllrlrlrrlrrllrrrrrr : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).r 1).r 2).r 0).r 1).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrllrrrrrrl check_rrlllrlrlrrlrrllrrrrrrr

theorem check_rrlllrlrlrrlrrllrrrrr : (((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).r 1).r 2).r 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrllrrrrrl check_rrlllrlrlrrlrrllrrrrrr

theorem check_rrlllrlrlrrlrrllrrrr : ((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).r 1).r 2).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrllrrrrl check_rrlllrlrlrrlrrllrrrrr

theorem check_rrlllrlrlrrlrrllrrr : (((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).r 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrllrrrl check_rrlllrlrlrrlrrllrrrr

theorem check_rrlllrlrlrrlrrllrr : ((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).r 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrllrrl check_rrlllrlrlrrlrrllrrr

theorem check_rrlllrlrlrrlrrllr : (((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).r 1).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrllrl check_rrlllrlrlrrlrrllrr

theorem check_rrlllrlrlrrlrrll : ((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).l 2).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrlll check_rrlllrlrlrrlrrllr

theorem check_rrlllrlrlrrlrrlrrlrlrrrl : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).l 0).r 1).l 2).r 0).r 1).r 2).l 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrlrrlrlrrrll check_rrlllrlrlrrlrrlrrlrlrrrlr

theorem check_rrlllrlrlrrlrrlrrlrlrrr : (((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).l 0).r 1).l 2).r 0).r 1).r 2).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrlrrlrlrrrl check_rrlllrlrlrrlrrlrrlrlrrrr

theorem check_rrlllrlrlrrlrrlrrlrlrr : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).l 0).r 1).l 2).r 0).r 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrlrrlrlrrl check_rrlllrlrlrrlrrlrrlrlrrr

theorem check_rrlllrlrlrrlrrlrrlrlr : (((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).l 0).r 1).l 2).r 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrlrrlrlrl check_rrlllrlrlrrlrrlrrlrlrr

theorem check_rrlllrlrlrrlrrlrrlrl : ((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).l 0).r 1).l 2).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrlrrlrll check_rrlllrlrlrrlrrlrrlrlr

theorem check_rrlllrlrlrrlrrlrrlr : (((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).l 0).r 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrlrrlrl check_rrlllrlrlrrlrrlrrlrr

theorem check_rrlllrlrlrrlrrlrrl : ((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).l 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrlrrll check_rrlllrlrlrrlrrlrrlr

theorem check_rrlllrlrlrrlrrlrrrlrlllll : (((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).r 0).l 1).r 0).l 2).l 1).l 0).l 2).l 3).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrlrrrlrllllll check_rrlllrlrlrrlrrlrrrlrlllllr

theorem check_rrlllrlrlrrlrrlrrrlrllll : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).r 0).l 1).r 0).l 2).l 1).l 0).l 2).ok :=
  Job.join _ 3 check_rrlllrlrlrrlrrlrrrlrlllll check_rrlllrlrlrrlrrlrrrlrllllr

theorem check_rrlllrlrlrrlrrlrrrlrlll : (((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).r 0).l 1).r 0).l 2).l 1).l 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrlrrrlrllll check_rrlllrlrlrrlrrlrrrlrlllr

theorem check_rrlllrlrlrrlrrlrrrlrll : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).r 0).l 1).r 0).l 2).l 1).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrlrrrlrlll check_rrlllrlrlrrlrrlrrrlrllr

theorem check_rrlllrlrlrrlrrlrrrlrl : (((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).r 0).l 1).r 0).l 2).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrlrrrlrll check_rrlllrlrlrrlrrlrrrlrlr

theorem check_rrlllrlrlrrlrrlrrrlr : ((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).r 0).l 1).r 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrlrrrlrl check_rrlllrlrlrrlrrlrrrlrr

theorem check_rrlllrlrlrrlrrlrrrl : (((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).r 0).l 1).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrlrrrll check_rrlllrlrlrrlrrlrrrlr

theorem check_rrlllrlrlrrlrrlrrr : ((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).r 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrlrrrl check_rrlllrlrlrrlrrlrrrr

theorem check_rrlllrlrlrrlrrlrr : (((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).r 1).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrlrrl check_rrlllrlrlrrlrrlrrr

theorem check_rrlllrlrlrrlrrlr : ((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).r 2).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrlrl check_rrlllrlrlrrlrrlrr

theorem check_rrlllrlrlrrlrrl : (((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).l 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrll check_rrlllrlrlrrlrrlr

theorem check_rrlllrlrlrrlrrrrlllrllrl : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).l 1).l 0).r 1).l 2).l 2).r 2).l 3).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrrrlllrllrll check_rrlllrlrlrrlrrrrlllrllrlr

theorem check_rrlllrlrlrrlrrrrlllrllr : (((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).l 1).l 0).r 1).l 2).l 2).r 2).ok :=
  Job.join _ 3 check_rrlllrlrlrrlrrrrlllrllrl check_rrlllrlrlrrlrrrrlllrllrr

theorem check_rrlllrlrlrrlrrrrlllrll : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).l 1).l 0).r 1).l 2).l 2).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrrrlllrlll check_rrlllrlrlrrlrrrrlllrllr

theorem check_rrlllrlrlrrlrrrrlllrl : (((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).l 1).l 0).r 1).l 2).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrrrlllrll check_rrlllrlrlrrlrrrrlllrlr

theorem check_rrlllrlrlrrlrrrrlllr : ((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).l 1).l 0).r 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrrrlllrl check_rrlllrlrlrrlrrrrlllrr

theorem check_rrlllrlrlrrlrrrrlll : (((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).l 1).l 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrrrllll check_rrlllrlrlrrlrrrrlllr

theorem check_rrlllrlrlrrlrrrrll : ((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).l 1).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrrrlll check_rrlllrlrlrrlrrrrllr

theorem check_rrlllrlrlrrlrrrrlrll : ((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrrrlrlll check_rrlllrlrlrrlrrrrlrllr

theorem check_rrlllrlrlrrlrrrrlrl : (((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrrrlrll check_rrlllrlrlrrlrrrrlrlr

theorem check_rrlllrlrlrrlrrrrlr : ((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrrrlrl check_rrlllrlrlrrlrrrrlrr

theorem check_rrlllrlrlrrlrrrrl : (((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrrrll check_rrlllrlrlrrlrrrrlr

theorem check_rrlllrlrlrrlrrrr : ((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrrrl check_rrlllrlrlrrlrrrrr

theorem check_rrlllrlrlrrlrrr : (((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrrl check_rrlllrlrlrrlrrrr

theorem check_rrlllrlrlrrlrr : ((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrl check_rrlllrlrlrrlrrr

theorem check_rrlllrlrlrrlr : (((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrl check_rrlllrlrlrrlrr

theorem check_rrlllrlrlrrl : ((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).ok :=
  Job.join _ 0 check_rrlllrlrlrrll check_rrlllrlrlrrlr

theorem check_rrlllrlrlrr : (((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).ok :=
  Job.join _ 3 check_rrlllrlrlrrl check_rrlllrlrlrrr

theorem check_rrlllrlrlr : ((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).ok :=
  Job.join _ 1 check_rrlllrlrlrl check_rrlllrlrlrr

theorem check_rrlllrlrl : (((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).ok :=
  Job.join _ 0 check_rrlllrlrll check_rrlllrlrlr

theorem check_rrlllrlrrrlr : ((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).r 0).ok :=
  Job.join _ 1 check_rrlllrlrrrlrl check_rrlllrlrrrlrr

theorem check_rrlllrlrrrl : (((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).ok :=
  Job.join _ 0 check_rrlllrlrrrll check_rrlllrlrrrlr

theorem check_rrlllrlrrr : ((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).ok :=
  Job.join _ 3 check_rrlllrlrrrl check_rrlllrlrrrr

theorem check_rrlllrlrr : (((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).ok :=
  Job.join _ 0 check_rrlllrlrrl check_rrlllrlrrr

theorem check_rrlllrlr : ((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).ok :=
  Job.join _ 2 check_rrlllrlrl check_rrlllrlrr

theorem check_rrlllrl : (((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).ok :=
  Job.join _ 3 check_rrlllrll check_rrlllrlr

theorem check_rrlllr : ((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).ok :=
  Job.join _ 3 check_rrlllrl check_rrlllrr

theorem check_rrlll : (((((upperJob.r 1).r 1).l 2).l 2).l 3).ok :=
  Job.join _ 2 check_rrllll check_rrlllr

theorem check_rrll : ((((upperJob.r 1).r 1).l 2).l 2).ok :=
  Job.join _ 3 check_rrlll check_rrllr

theorem check_rrlrlllrllr : (((((((((((upperJob.r 1).r 1).l 2).r 2).l 0).l 3).l 1).r 0).l 2).l 3).r 3).ok :=
  Job.join _ 3 check_rrlrlllrllrl check_rrlrlllrllrr

theorem check_rrlrlllrll : ((((((((((upperJob.r 1).r 1).l 2).r 2).l 0).l 3).l 1).r 0).l 2).l 3).ok :=
  Job.join _ 3 check_rrlrlllrlll check_rrlrlllrllr

theorem check_rrlrlllrl : (((((((((upperJob.r 1).r 1).l 2).r 2).l 0).l 3).l 1).r 0).l 2).ok :=
  Job.join _ 3 check_rrlrlllrll check_rrlrlllrlr

theorem check_rrlrlllr : ((((((((upperJob.r 1).r 1).l 2).r 2).l 0).l 3).l 1).r 0).ok :=
  Job.join _ 2 check_rrlrlllrl check_rrlrlllrr

theorem check_rrlrlll : (((((((upperJob.r 1).r 1).l 2).r 2).l 0).l 3).l 1).ok :=
  Job.join _ 0 check_rrlrllll check_rrlrlllr

theorem check_rrlrll : ((((((upperJob.r 1).r 1).l 2).r 2).l 0).l 3).ok :=
  Job.join _ 1 check_rrlrlll check_rrlrllr

theorem check_rrlrl : (((((upperJob.r 1).r 1).l 2).r 2).l 0).ok :=
  Job.join _ 3 check_rrlrll check_rrlrlr

theorem check_rrlr : ((((upperJob.r 1).r 1).l 2).r 2).ok :=
  Job.join _ 0 check_rrlrl check_rrlrr

theorem check_rrl : (((upperJob.r 1).r 1).l 2).ok :=
  Job.join _ 2 check_rrll check_rrlr

theorem check_rr : ((upperJob.r 1).r 1).ok :=
  Job.join _ 2 check_rrl check_rrr

theorem check_r : (upperJob.r 1).ok :=
  Job.join _ 1 check_rl check_rr

theorem check_root : upperJob.ok :=
  Job.join _ 1 check_l check_r

end StatePeaks.Proof.CorrectionProof.HighTree
