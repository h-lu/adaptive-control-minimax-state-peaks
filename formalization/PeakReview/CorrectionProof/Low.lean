module

public import PeakReview.CorrectionProof.Low.Part00
public import PeakReview.CorrectionProof.Low.Part01
public import PeakReview.CorrectionProof.Low.Part02
public import PeakReview.CorrectionProof.Low.Part03
public import PeakReview.CorrectionProof.Low.Part04
public import PeakReview.CorrectionProof.Low.Part05
public import PeakReview.CorrectionProof.Low.Part06
public import PeakReview.CorrectionProof.Low.Part07
public import PeakReview.CorrectionProof.Low.Part08
public import PeakReview.CorrectionProof.Low.Part09
public import PeakReview.CorrectionProof.Low.Part10
public import PeakReview.CorrectionProof.Low.Part11
public import PeakReview.CorrectionProof.Low.Part12
public import PeakReview.CorrectionProof.Low.Part13
public import PeakReview.CorrectionProof.Low.Part14
public import PeakReview.CorrectionProof.Low.Part15
public import PeakReview.CorrectionProof.Low.Part16
public import PeakReview.CorrectionProof.Low.Part17
public import PeakReview.CorrectionProof.Low.Part18
public import PeakReview.CorrectionProof.Low.Part19
public import PeakReview.CorrectionProof.Low.Part20
public import PeakReview.CorrectionProof.Low.Part21
public import PeakReview.CorrectionProof.Low.Part22
public import PeakReview.CorrectionProof.Low.Part23
public import PeakReview.CorrectionProof.Low.Part24
public import PeakReview.CorrectionProof.Low.Part25
public import PeakReview.CorrectionProof.Low.Part26
public import PeakReview.CorrectionProof.Low.Part27
public import PeakReview.CorrectionProof.Low.Part28
public import PeakReview.CorrectionProof.Low.Part29

/-!
Join the checked subtrees covering all 138559 low leaves.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.CorrectionProof.LowTree

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrlrllrrlr : (((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).l 1).r 0).r 1).l 3).r 2).ok :=
  Job.join _ 4 check_llllllrlrllrrlrl check_llllllrlrllrrlrr

theorem check_llllllrlrllrrl : ((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).l 1).r 0).r 1).l 3).ok :=
  Job.join _ 2 check_llllllrlrllrrll check_llllllrlrllrrlr

theorem check_llllllrlrllrr : (((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).l 1).r 0).r 1).ok :=
  Job.join _ 3 check_llllllrlrllrrl check_llllllrlrllrrr

theorem check_llllllrlrllr : ((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).l 1).r 0).ok :=
  Job.join _ 1 check_llllllrlrllrl check_llllllrlrllrr

theorem check_llllllrlrll : (((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).l 1).ok :=
  Job.join _ 0 check_llllllrlrlll check_llllllrlrllr

theorem check_llllllrlrlrrrlrrlllr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).r 1).r 3).r 0).l 1).r 0).r 4).l 3).l 1).l 2).r 4).ok :=
  Job.join _ 3 check_llllllrlrlrrrlrrlllrl check_llllllrlrlrrrlrrlllrr

theorem check_llllllrlrlrrrlrrlll : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).r 1).r 3).r 0).l 1).r 0).r 4).l 3).l 1).l 2).ok :=
  Job.join _ 4 check_llllllrlrlrrrlrrllll check_llllllrlrlrrrlrrlllr

theorem check_llllllrlrlrrrlrrll : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).r 1).r 3).r 0).l 1).r 0).r 4).l 3).l 1).ok :=
  Job.join _ 2 check_llllllrlrlrrrlrrlll check_llllllrlrlrrrlrrllr

theorem check_llllllrlrlrrrlrrl : (((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).r 1).r 3).r 0).l 1).r 0).r 4).l 3).ok :=
  Job.join _ 1 check_llllllrlrlrrrlrrll check_llllllrlrlrrrlrrlr

theorem check_llllllrlrlrrrlrr : ((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).r 1).r 3).r 0).l 1).r 0).r 4).ok :=
  Job.join _ 3 check_llllllrlrlrrrlrrl check_llllllrlrlrrrlrrr

theorem check_llllllrlrlrrrlr : (((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).r 1).r 3).r 0).l 1).r 0).ok :=
  Job.join _ 4 check_llllllrlrlrrrlrl check_llllllrlrlrrrlrr

theorem check_llllllrlrlrrrl : ((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).r 1).r 3).r 0).l 1).ok :=
  Job.join _ 0 check_llllllrlrlrrrll check_llllllrlrlrrrlr

theorem check_llllllrlrlrrr : (((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).r 1).r 3).r 0).ok :=
  Job.join _ 1 check_llllllrlrlrrrl check_llllllrlrlrrrr

theorem check_llllllrlrlrr : ((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).r 1).r 3).ok :=
  Job.join _ 0 check_llllllrlrlrrl check_llllllrlrlrrr

theorem check_llllllrlrlr : (((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).r 1).ok :=
  Job.join _ 3 check_llllllrlrlrl check_llllllrlrlrr

theorem check_llllllrlrl : ((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).l 0).ok :=
  Job.join _ 1 check_llllllrlrll check_llllllrlrlr

theorem check_llllllrlrrllrrlr : ((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).l 1).l 0).r 1).r 3).l 0).r 1).ok :=
  Job.join _ 4 check_llllllrlrrllrrlrl check_llllllrlrrllrrlrr

theorem check_llllllrlrrllrrl : (((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).l 1).l 0).r 1).r 3).l 0).ok :=
  Job.join _ 1 check_llllllrlrrllrrll check_llllllrlrrllrrlr

theorem check_llllllrlrrllrr : ((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).l 1).l 0).r 1).r 3).ok :=
  Job.join _ 0 check_llllllrlrrllrrl check_llllllrlrrllrrr

theorem check_llllllrlrrllr : (((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).l 1).l 0).r 1).ok :=
  Job.join _ 3 check_llllllrlrrllrl check_llllllrlrrllrr

theorem check_llllllrlrrll : ((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).l 1).l 0).ok :=
  Job.join _ 1 check_llllllrlrrlll check_llllllrlrrllr

theorem check_llllllrlrrl : (((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).l 1).ok :=
  Job.join _ 0 check_llllllrlrrll check_llllllrlrrlr

theorem check_llllllrlrrrllrll : ((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).l 3).r 2).l 4).l 1).ok :=
  Job.join _ 2 check_llllllrlrrrllrlll check_llllllrlrrrllrllr

theorem check_llllllrlrrrllrl : (((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).l 3).r 2).l 4).ok :=
  Job.join _ 1 check_llllllrlrrrllrll check_llllllrlrrrllrlr

theorem check_llllllrlrrrllr : ((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).l 3).r 2).ok :=
  Job.join _ 4 check_llllllrlrrrllrl check_llllllrlrrrllrr

theorem check_llllllrlrrrll : (((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).l 3).ok :=
  Job.join _ 2 check_llllllrlrrrlll check_llllllrlrrrllr

theorem check_llllllrlrrrlrllrl : (((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).l 3).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrll check_llllllrlrrrlrllrlr

theorem check_llllllrlrrrlrllrrllrr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).r 0).ok :=
  Job.join _ 2 check_llllllrlrrrlrllrrllrrl check_llllllrlrrrlrllrrllrrr

theorem check_llllllrlrrrlrllrrllr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).r 4).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrllrl check_llllllrlrrrlrllrrllrr

theorem check_llllllrlrrrlrllrrll : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).l 0).ok :=
  Job.join _ 4 check_llllllrlrrrlrllrrlll check_llllllrlrrrlrllrrllr

theorem check_llllllrlrrrlrllrrl : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).l 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrllrrll check_llllllrlrrrlrllrrlr

theorem check_llllllrlrrrlrllrr : (((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).r 3).ok :=
  Job.join _ 1 check_llllllrlrrrlrllrrl check_llllllrlrrrlrllrrr

theorem check_llllllrlrrrlrllr : ((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).r 4).ok :=
  Job.join _ 3 check_llllllrlrrrlrllrl check_llllllrlrrrlrllrr

theorem check_llllllrlrrrlrll : (((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).l 2).ok :=
  Job.join _ 4 check_llllllrlrrrlrlll check_llllllrlrrrlrllr

theorem check_llllllrlrrrlrlrlr : (((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).r 1).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrlrl check_llllllrlrrrlrlrlrr

theorem check_llllllrlrrrlrlrl : ((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).l 4).ok :=
  Job.join _ 1 check_llllllrlrrrlrlrll check_llllllrlrrrlrlrlr

theorem check_llllllrlrrrlrlrrllrlrlrlll : ((((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).r 0).l 1).l 2).l 4).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrrllrlrlrllll check_llllllrlrrrlrlrrllrlrlrlllr

theorem check_llllllrlrrrlrlrrllrlrlrll : (((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).r 0).l 1).l 2).ok :=
  Job.join _ 4 check_llllllrlrrrlrlrrllrlrlrlll check_llllllrlrrrlrlrrllrlrlrllr

theorem check_llllllrlrrrlrlrrllrlrlrl : ((((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).r 0).l 1).ok :=
  Job.join _ 2 check_llllllrlrrrlrlrrllrlrlrll check_llllllrlrrrlrlrrllrlrlrlr

theorem check_llllllrlrrrlrlrrllrlrlr : (((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).r 0).ok :=
  Job.join _ 1 check_llllllrlrrrlrlrrllrlrlrl check_llllllrlrrrlrlrrllrlrlrr

theorem check_llllllrlrrrlrlrrllrlrl : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).l 3).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrrllrlrll check_llllllrlrrrlrlrrllrlrlr

theorem check_llllllrlrrrlrlrrllrlr : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).r 4).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrrllrlrl check_llllllrlrrrlrlrrllrlrr

theorem check_llllllrlrrrlrlrrllrl : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).l 2).ok :=
  Job.join _ 4 check_llllllrlrrrlrlrrllrll check_llllllrlrrrlrlrrllrlr

theorem check_llllllrlrrrlrlrrllr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).r 3).ok :=
  Job.join _ 2 check_llllllrlrrrlrlrrllrl check_llllllrlrrrlrlrrllrr

theorem check_llllllrlrrrlrlrrll : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).l 0).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrrlll check_llllllrlrrrlrlrrllr

theorem check_llllllrlrrrlrlrrl : (((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).l 1).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrrll check_llllllrlrrrlrlrrlr

theorem check_llllllrlrrrlrlrrrrll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).r 1).r 3).l 0).l 2).ok :=
  Job.join _ 4 check_llllllrlrrrlrlrrrrlll check_llllllrlrrrlrlrrrrllr

theorem check_llllllrlrrrlrlrrrrl : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).r 1).r 3).l 0).ok :=
  Job.join _ 2 check_llllllrlrrrlrlrrrrll check_llllllrlrrrlrlrrrrlr

theorem check_llllllrlrrrlrlrrrr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).r 1).r 3).ok :=
  Job.join _ 0 check_llllllrlrrrlrlrrrrl check_llllllrlrrrlrlrrrrr

theorem check_llllllrlrrrlrlrrr : (((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).r 1).ok :=
  Job.join _ 3 check_llllllrlrrrlrlrrrl check_llllllrlrrrlrlrrrr

theorem check_llllllrlrrrlrlrr : ((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).r 4).ok :=
  Job.join _ 1 check_llllllrlrrrlrlrrl check_llllllrlrrrlrlrrr

theorem check_llllllrlrrrlrlr : (((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).r 2).ok :=
  Job.join _ 4 check_llllllrlrrrlrlrl check_llllllrlrrrlrlrr

theorem check_llllllrlrrrlrl : ((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).l 1).ok :=
  Job.join _ 2 check_llllllrlrrrlrll check_llllllrlrrrlrlr

theorem check_llllllrlrrrlr : (((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).r 3).ok :=
  Job.join _ 1 check_llllllrlrrrlrl check_llllllrlrrrlrr

theorem check_llllllrlrrrl : ((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).l 0).ok :=
  Job.join _ 3 check_llllllrlrrrll check_llllllrlrrrlr

theorem check_llllllrlrrr : (((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).r 1).ok :=
  Job.join _ 0 check_llllllrlrrrl check_llllllrlrrrr

theorem check_llllllrlrr : ((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).r 0).ok :=
  Job.join _ 1 check_llllllrlrrl check_llllllrlrrr

theorem check_llllllrlr : (((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).r 4).ok :=
  Job.join _ 0 check_llllllrlrl check_llllllrlrr

theorem check_llllllrl : ((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).l 1).ok :=
  Job.join _ 4 check_llllllrll check_llllllrlr

theorem check_llllllrrlllrrlr : (((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).l 0).l 1).l 0).r 4).r 2).l 1).r 3).ok :=
  Job.join _ 0 check_llllllrrlllrrlrl check_llllllrrlllrrlrr

theorem check_llllllrrlllrrl : ((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).l 0).l 1).l 0).r 4).r 2).l 1).ok :=
  Job.join _ 3 check_llllllrrlllrrll check_llllllrrlllrrlr

theorem check_llllllrrlllrr : (((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).l 0).l 1).l 0).r 4).r 2).ok :=
  Job.join _ 1 check_llllllrrlllrrl check_llllllrrlllrrr

theorem check_llllllrrlllr : ((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).l 0).l 1).l 0).r 4).ok :=
  Job.join _ 2 check_llllllrrlllrl check_llllllrrlllrr

theorem check_llllllrrlll : (((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).l 0).l 1).l 0).ok :=
  Job.join _ 4 check_llllllrrllll check_llllllrrlllr

theorem check_llllllrrll : ((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).l 0).l 1).ok :=
  Job.join _ 0 check_llllllrrlll check_llllllrrllr

theorem check_llllllrrl : (((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).l 0).ok :=
  Job.join _ 1 check_llllllrrll check_llllllrrlr

theorem check_llllllrrrrllr : (((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).r 0).r 4).l 1).l 0).r 3).ok :=
  Job.join _ 1 check_llllllrrrrllrl check_llllllrrrrllrr

theorem check_llllllrrrrll : ((((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).r 0).r 4).l 1).l 0).ok :=
  Job.join _ 3 check_llllllrrrrlll check_llllllrrrrllr

theorem check_llllllrrrrl : (((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).r 0).r 4).l 1).ok :=
  Job.join _ 0 check_llllllrrrrll check_llllllrrrrlr

theorem check_llllllrrrr : ((((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).r 0).r 4).ok :=
  Job.join _ 1 check_llllllrrrrl check_llllllrrrrr

theorem check_llllllrrr : (((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).r 0).ok :=
  Job.join _ 4 check_llllllrrrl check_llllllrrrr

theorem check_llllllrr : ((((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).r 1).ok :=
  Job.join _ 0 check_llllllrrl check_llllllrrr

theorem check_llllllr : (((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).r 3).ok :=
  Job.join _ 1 check_llllllrl check_llllllrr

theorem check_llllll : ((((((extended.l 0).l 2).l 1).l 0).l 3).l 2).ok :=
  Job.join _ 3 check_lllllll check_llllllr

theorem check_lllllrrrllrrllrrl : (((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).l 0).r 1).r 0).l 1).l 2).r 4).r 3).l 0).ok :=
  Job.join _ 1 check_lllllrrrllrrllrrll check_lllllrrrllrrllrrlr

theorem check_lllllrrrllrrllrr : ((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).l 0).r 1).r 0).l 1).l 2).r 4).r 3).ok :=
  Job.join _ 0 check_lllllrrrllrrllrrl check_lllllrrrllrrllrrr

theorem check_lllllrrrllrrllr : (((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).l 0).r 1).r 0).l 1).l 2).r 4).ok :=
  Job.join _ 3 check_lllllrrrllrrllrl check_lllllrrrllrrllrr

theorem check_lllllrrrllrrll : ((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).l 0).r 1).r 0).l 1).l 2).ok :=
  Job.join _ 4 check_lllllrrrllrrlll check_lllllrrrllrrllr

theorem check_lllllrrrllrrl : (((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).l 0).r 1).r 0).l 1).ok :=
  Job.join _ 2 check_lllllrrrllrrll check_lllllrrrllrrlr

theorem check_lllllrrrllrr : ((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).l 0).r 1).r 0).ok :=
  Job.join _ 1 check_lllllrrrllrrl check_lllllrrrllrrr

theorem check_lllllrrrllr : (((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).l 0).r 1).ok :=
  Job.join _ 0 check_lllllrrrllrl check_lllllrrrllrr

theorem check_lllllrrrll : ((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).l 0).ok :=
  Job.join _ 1 check_lllllrrrlll check_lllllrrrllr

theorem check_lllllrrrlrrlrrlrlrrrl : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).r 0).r 1).l 2).r 1).r 3).l 4).r 2).l 0).r 4).r 1).r 3).l 0).ok :=
  Job.join _ 0 check_lllllrrrlrrlrrlrlrrrll check_lllllrrrlrrlrrlrlrrrlr

theorem check_lllllrrrlrrlrrlrlrrr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).r 0).r 1).l 2).r 1).r 3).l 4).r 2).l 0).r 4).r 1).r 3).ok :=
  Job.join _ 0 check_lllllrrrlrrlrrlrlrrrl check_lllllrrrlrrlrrlrlrrrr

theorem check_lllllrrrlrrlrrlrlrr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).r 0).r 1).l 2).r 1).r 3).l 4).r 2).l 0).r 4).r 1).ok :=
  Job.join _ 3 check_lllllrrrlrrlrrlrlrrl check_lllllrrrlrrlrrlrlrrr

theorem check_lllllrrrlrrlrrlrlr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).r 0).r 1).l 2).r 1).r 3).l 4).r 2).l 0).r 4).ok :=
  Job.join _ 1 check_lllllrrrlrrlrrlrlrl check_lllllrrrlrrlrrlrlrr

theorem check_lllllrrrlrrlrrlrl : (((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).r 0).r 1).l 2).r 1).r 3).l 4).r 2).l 0).ok :=
  Job.join _ 4 check_lllllrrrlrrlrrlrll check_lllllrrrlrrlrrlrlr

theorem check_lllllrrrlrrlrrlr : ((((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).r 0).r 1).l 2).r 1).r 3).l 4).r 2).ok :=
  Job.join _ 0 check_lllllrrrlrrlrrlrl check_lllllrrrlrrlrrlrr

theorem check_lllllrrrlrrlrrl : (((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).r 0).r 1).l 2).r 1).r 3).l 4).ok :=
  Job.join _ 2 check_lllllrrrlrrlrrll check_lllllrrrlrrlrrlr

theorem check_lllllrrrlrrlrr : ((((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).r 0).r 1).l 2).r 1).r 3).ok :=
  Job.join _ 4 check_lllllrrrlrrlrrl check_lllllrrrlrrlrrr

theorem check_lllllrrrlrrlr : (((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).r 0).r 1).l 2).r 1).ok :=
  Job.join _ 3 check_lllllrrrlrrlrl check_lllllrrrlrrlrr

theorem check_lllllrrrlrrl : ((((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).r 0).r 1).l 2).ok :=
  Job.join _ 1 check_lllllrrrlrrll check_lllllrrrlrrlr

theorem check_lllllrrrlrr : (((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).r 0).r 1).ok :=
  Job.join _ 2 check_lllllrrrlrrl check_lllllrrrlrrr

theorem check_lllllrrrlr : ((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).r 0).ok :=
  Job.join _ 1 check_lllllrrrlrl check_lllllrrrlrr

theorem check_lllllrrrl : (((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).l 4).ok :=
  Job.join _ 0 check_lllllrrrll check_lllllrrrlr

theorem check_lllllrrrrll : (((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).r 4).l 0).l 1).ok :=
  Job.join _ 0 check_lllllrrrrlll check_lllllrrrrllr

theorem check_lllllrrrrl : ((((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).r 4).l 0).ok :=
  Job.join _ 1 check_lllllrrrrll check_lllllrrrrlr

theorem check_lllllrrrr : (((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).r 4).ok :=
  Job.join _ 0 check_lllllrrrrl check_lllllrrrrr

theorem check_lllllrrr : ((((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).r 3).ok :=
  Job.join _ 4 check_lllllrrrl check_lllllrrrr

theorem check_lllllrr : (((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).r 1).ok :=
  Job.join _ 3 check_lllllrrl check_lllllrrr

theorem check_lllllr : ((((((extended.l 0).l 2).l 1).l 0).l 3).r 2).ok :=
  Job.join _ 1 check_lllllrl check_lllllrr

theorem check_lllll : (((((extended.l 0).l 2).l 1).l 0).l 3).ok :=
  Job.join _ 2 check_llllll check_lllllr

theorem check_llllrlll : ((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).l 4).ok :=
  Job.join _ 0 check_llllrllll check_llllrlllr

theorem check_llllrllrlrlrrlrrr : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).l 0).r 1).l 3).r 0).r 1).l 3).r 1).r 0).r 4).ok :=
  Job.join _ 2 check_llllrllrlrlrrlrrrl check_llllrllrlrlrrlrrrr

theorem check_llllrllrlrlrrlrr : ((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).l 0).r 1).l 3).r 0).r 1).l 3).r 1).r 0).ok :=
  Job.join _ 4 check_llllrllrlrlrrlrrl check_llllrllrlrlrrlrrr

theorem check_llllrllrlrlrrlr : (((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).l 0).r 1).l 3).r 0).r 1).l 3).r 1).ok :=
  Job.join _ 0 check_llllrllrlrlrrlrl check_llllrllrlrlrrlrr

theorem check_llllrllrlrlrrl : ((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).l 0).r 1).l 3).r 0).r 1).l 3).ok :=
  Job.join _ 1 check_llllrllrlrlrrll check_llllrllrlrlrrlr

theorem check_llllrllrlrlrr : (((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).l 0).r 1).l 3).r 0).r 1).ok :=
  Job.join _ 3 check_llllrllrlrlrrl check_llllrllrlrlrrr

theorem check_llllrllrlrlr : ((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).l 0).r 1).l 3).r 0).ok :=
  Job.join _ 1 check_llllrllrlrlrl check_llllrllrlrlrr

theorem check_llllrllrlrl : (((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).l 0).r 1).l 3).ok :=
  Job.join _ 0 check_llllrllrlrll check_llllrllrlrlr

theorem check_llllrllrlr : ((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).l 0).r 1).ok :=
  Job.join _ 3 check_llllrllrlrl check_llllrllrlrr

theorem check_llllrllrl : (((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).l 0).ok :=
  Job.join _ 1 check_llllrllrll check_llllrllrlr

theorem check_llllrllrrlrlllllrrrlll : ((((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).r 4).l 2).l 3).l 0).ok :=
  Job.join _ 1 check_llllrllrrlrlllllrrrllll check_llllrllrrlrlllllrrrlllr

theorem check_llllrllrrlrlllllrrrll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).r 4).l 2).l 3).ok :=
  Job.join _ 0 check_llllrllrrlrlllllrrrlll check_llllrllrrlrlllllrrrllr

theorem check_llllrllrrlrlllllrrrl : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).r 4).l 2).ok :=
  Job.join _ 3 check_llllrllrrlrlllllrrrll check_llllrllrrlrlllllrrrlr

theorem check_llllrllrrlrlllllrrr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).r 4).ok :=
  Job.join _ 2 check_llllrllrrlrlllllrrrl check_llllrllrrlrlllllrrrr

theorem check_llllrllrrlrlllllrr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).r 2).ok :=
  Job.join _ 4 check_llllrllrrlrlllllrrl check_llllrllrrlrlllllrrr

theorem check_llllrllrrlrlllllr : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).r 0).ok :=
  Job.join _ 2 check_llllrllrrlrlllllrl check_llllrllrrlrlllllrr

theorem check_llllrllrrlrlllll : ((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).l 4).ok :=
  Job.join _ 0 check_llllrllrrlrllllll check_llllrllrrlrlllllr

theorem check_llllrllrrlrllllrr : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).r 0).ok :=
  Job.join _ 2 check_llllrllrrlrllllrrl check_llllrllrrlrllllrrr

theorem check_llllrllrrlrllllr : ((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).r 4).ok :=
  Job.join _ 0 check_llllrllrrlrllllrl check_llllrllrrlrllllrr

theorem check_llllrllrrlrllll : (((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).l 3).ok :=
  Job.join _ 4 check_llllrllrrlrlllll check_llllrllrrlrllllr

theorem check_llllrllrrlrlll : ((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).l 1).ok :=
  Job.join _ 3 check_llllrllrrlrllll check_llllrllrrlrlllr

theorem check_llllrllrrlrll : (((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).l 0).ok :=
  Job.join _ 1 check_llllrllrrlrlll check_llllrllrrlrllr

theorem check_llllrllrrlrl : ((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).l 1).ok :=
  Job.join _ 0 check_llllrllrrlrll check_llllrllrrlrlr

theorem check_llllrllrrlrrlrrllll : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).r 1).l 0).r 2).r 4).l 3).l 1).l 2).l 0).ok :=
  Job.join _ 4 check_llllrllrrlrrlrrlllll check_llllrllrrlrrlrrllllr

theorem check_llllrllrrlrrlrrlll : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).r 1).l 0).r 2).r 4).l 3).l 1).l 2).ok :=
  Job.join _ 0 check_llllrllrrlrrlrrllll check_llllrllrrlrrlrrlllr

theorem check_llllrllrrlrrlrrll : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).r 1).l 0).r 2).r 4).l 3).l 1).ok :=
  Job.join _ 2 check_llllrllrrlrrlrrlll check_llllrllrrlrrlrrllr

theorem check_llllrllrrlrrlrrl : ((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).r 1).l 0).r 2).r 4).l 3).ok :=
  Job.join _ 1 check_llllrllrrlrrlrrll check_llllrllrrlrrlrrlr

theorem check_llllrllrrlrrlrr : (((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).r 1).l 0).r 2).r 4).ok :=
  Job.join _ 3 check_llllrllrrlrrlrrl check_llllrllrrlrrlrrr

theorem check_llllrllrrlrrlr : ((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).r 1).l 0).r 2).ok :=
  Job.join _ 4 check_llllrllrrlrrlrl check_llllrllrrlrrlrr

theorem check_llllrllrrlrrl : (((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).r 1).l 0).ok :=
  Job.join _ 2 check_llllrllrrlrrll check_llllrllrrlrrlr

theorem check_llllrllrrlrr : ((((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).r 1).ok :=
  Job.join _ 0 check_llllrllrrlrrl check_llllrllrrlrrr

theorem check_llllrllrrlr : (((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).r 1).ok :=
  Job.join _ 1 check_llllrllrrlrl check_llllrllrrlrr

theorem check_llllrllrrl : ((((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).l 3).ok :=
  Job.join _ 1 check_llllrllrrll check_llllrllrrlr

theorem check_llllrllrr : (((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).r 0).ok :=
  Job.join _ 3 check_llllrllrrl check_llllrllrrr

theorem check_llllrllr : ((((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).r 4).ok :=
  Job.join _ 0 check_llllrllrl check_llllrllrr

theorem check_llllrll : (((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).l 2).ok :=
  Job.join _ 4 check_llllrlll check_llllrllr

theorem check_llllrl : ((((((extended.l 0).l 2).l 1).l 0).r 3).l 1).ok :=
  Job.join _ 2 check_llllrll check_llllrlr

theorem check_llllrrllrrr : (((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).l 4).r 0).r 3).r 1).ok :=
  Job.join _ 4 check_llllrrllrrrl check_llllrrllrrrr

theorem check_llllrrllrr : ((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).l 4).r 0).r 3).ok :=
  Job.join _ 1 check_llllrrllrrl check_llllrrllrrr

theorem check_llllrrllr : (((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).l 4).r 0).ok :=
  Job.join _ 3 check_llllrrllrl check_llllrrllrr

theorem check_llllrrll : ((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).l 4).ok :=
  Job.join _ 0 check_llllrrlll check_llllrrllr

theorem check_llllrrlrlrllllrllrrr : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).l 3).r 0).l 1).l 0).l 1).l 2).r 4).l 3).l 0).r 1).r 2).r 0).ok :=
  Job.join _ 4 check_llllrrlrlrllllrllrrrl check_llllrrlrlrllllrllrrrr

theorem check_llllrrlrlrllllrllrr : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).l 3).r 0).l 1).l 0).l 1).l 2).r 4).l 3).l 0).r 1).r 2).ok :=
  Job.join _ 0 check_llllrrlrlrllllrllrrl check_llllrrlrlrllllrllrrr

theorem check_llllrrlrlrllllrllr : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).l 3).r 0).l 1).l 0).l 1).l 2).r 4).l 3).l 0).r 1).ok :=
  Job.join _ 2 check_llllrrlrlrllllrllrl check_llllrrlrlrllllrllrr

theorem check_llllrrlrlrllllrll : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).l 3).r 0).l 1).l 0).l 1).l 2).r 4).l 3).l 0).ok :=
  Job.join _ 1 check_llllrrlrlrllllrlll check_llllrrlrlrllllrllr

theorem check_llllrrlrlrllllrl : ((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).l 3).r 0).l 1).l 0).l 1).l 2).r 4).l 3).ok :=
  Job.join _ 0 check_llllrrlrlrllllrll check_llllrrlrlrllllrlr

theorem check_llllrrlrlrllllr : (((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).l 3).r 0).l 1).l 0).l 1).l 2).r 4).ok :=
  Job.join _ 3 check_llllrrlrlrllllrl check_llllrrlrlrllllrr

theorem check_llllrrlrlrllll : ((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).l 3).r 0).l 1).l 0).l 1).l 2).ok :=
  Job.join _ 4 check_llllrrlrlrlllll check_llllrrlrlrllllr

theorem check_llllrrlrlrlll : (((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).l 3).r 0).l 1).l 0).l 1).ok :=
  Job.join _ 2 check_llllrrlrlrllll check_llllrrlrlrlllr

theorem check_llllrrlrlrll : ((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).l 3).r 0).l 1).l 0).ok :=
  Job.join _ 1 check_llllrrlrlrlll check_llllrrlrlrllr

theorem check_llllrrlrlrl : (((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).l 3).r 0).l 1).ok :=
  Job.join _ 0 check_llllrrlrlrll check_llllrrlrlrlr

theorem check_llllrrlrlr : ((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).l 3).r 0).ok :=
  Job.join _ 1 check_llllrrlrlrl check_llllrrlrlrr

theorem check_llllrrlrl : (((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).l 3).ok :=
  Job.join _ 0 check_llllrrlrll check_llllrrlrlr

theorem check_llllrrlr : ((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).r 4).ok :=
  Job.join _ 3 check_llllrrlrl check_llllrrlrr

theorem check_llllrrl : (((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).l 2).ok :=
  Job.join _ 4 check_llllrrll check_llllrrlr

theorem check_llllrrrlllrrrlrlr : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).l 0).r 1).r 0).r 1).l 3).r 2).l 4).r 0).ok :=
  Job.join _ 1 check_llllrrrlllrrrlrlrl check_llllrrrlllrrrlrlrr

theorem check_llllrrrlllrrrlrl : ((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).l 0).r 1).r 0).r 1).l 3).r 2).l 4).ok :=
  Job.join _ 0 check_llllrrrlllrrrlrll check_llllrrrlllrrrlrlr

theorem check_llllrrrlllrrrlr : (((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).l 0).r 1).r 0).r 1).l 3).r 2).ok :=
  Job.join _ 4 check_llllrrrlllrrrlrl check_llllrrrlllrrrlrr

theorem check_llllrrrlllrrrl : ((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).l 0).r 1).r 0).r 1).l 3).ok :=
  Job.join _ 2 check_llllrrrlllrrrll check_llllrrrlllrrrlr

theorem check_llllrrrlllrrr : (((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).l 0).r 1).r 0).r 1).ok :=
  Job.join _ 3 check_llllrrrlllrrrl check_llllrrrlllrrrr

theorem check_llllrrrlllrr : ((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).l 0).r 1).r 0).ok :=
  Job.join _ 1 check_llllrrrlllrrl check_llllrrrlllrrr

theorem check_llllrrrlllr : (((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).l 0).r 1).ok :=
  Job.join _ 0 check_llllrrrlllrl check_llllrrrlllrr

theorem check_llllrrrlll : ((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).l 0).ok :=
  Job.join _ 1 check_llllrrrllll check_llllrrrlllr

theorem check_llllrrrllrrrllrlrllll : (((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).r 0).r 1).r 2).l 4).l 0).r 1).l 3).r 1).l 2).l 4).l 0).l 3).ok :=
  Job.join _ 1 check_llllrrrllrrrllrlrlllll check_llllrrrllrrrllrlrllllr

theorem check_llllrrrllrrrllrlrlll : ((((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).r 0).r 1).r 2).l 4).l 0).r 1).l 3).r 1).l 2).l 4).l 0).ok :=
  Job.join _ 3 check_llllrrrllrrrllrlrllll check_llllrrrllrrrllrlrlllr

theorem check_llllrrrllrrrllrlrll : (((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).r 0).r 1).r 2).l 4).l 0).r 1).l 3).r 1).l 2).l 4).ok :=
  Job.join _ 0 check_llllrrrllrrrllrlrlll check_llllrrrllrrrllrlrllr

theorem check_llllrrrllrrrllrlrl : ((((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).r 0).r 1).r 2).l 4).l 0).r 1).l 3).r 1).l 2).ok :=
  Job.join _ 4 check_llllrrrllrrrllrlrll check_llllrrrllrrrllrlrlr

theorem check_llllrrrllrrrllrlr : (((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).r 0).r 1).r 2).l 4).l 0).r 1).l 3).r 1).ok :=
  Job.join _ 2 check_llllrrrllrrrllrlrl check_llllrrrllrrrllrlrr

theorem check_llllrrrllrrrllrl : ((((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).r 0).r 1).r 2).l 4).l 0).r 1).l 3).ok :=
  Job.join _ 1 check_llllrrrllrrrllrll check_llllrrrllrrrllrlr

theorem check_llllrrrllrrrllr : (((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).r 0).r 1).r 2).l 4).l 0).r 1).ok :=
  Job.join _ 3 check_llllrrrllrrrllrl check_llllrrrllrrrllrr

theorem check_llllrrrllrrrll : ((((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).r 0).r 1).r 2).l 4).l 0).ok :=
  Job.join _ 1 check_llllrrrllrrrlll check_llllrrrllrrrllr

theorem check_llllrrrllrrrl : (((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).r 0).r 1).r 2).l 4).ok :=
  Job.join _ 0 check_llllrrrllrrrll check_llllrrrllrrrlr

theorem check_llllrrrllrrr : ((((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).r 0).r 1).r 2).ok :=
  Job.join _ 4 check_llllrrrllrrrl check_llllrrrllrrrr

theorem check_llllrrrllrr : (((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).r 0).r 1).ok :=
  Job.join _ 2 check_llllrrrllrrl check_llllrrrllrrr

theorem check_llllrrrllr : ((((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).r 0).ok :=
  Job.join _ 1 check_llllrrrllrl check_llllrrrllrr

theorem check_llllrrrll : (((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).l 3).ok :=
  Job.join _ 0 check_llllrrrlll check_llllrrrllr

theorem check_llllrrrl : ((((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).l 4).ok :=
  Job.join _ 3 check_llllrrrll check_llllrrrlr

theorem check_llllrrr : (((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).r 2).ok :=
  Job.join _ 4 check_llllrrrl check_llllrrrr

theorem check_llllrr : ((((((extended.l 0).l 2).l 1).l 0).r 3).r 1).ok :=
  Job.join _ 2 check_llllrrl check_llllrrr

theorem check_llllr : (((((extended.l 0).l 2).l 1).l 0).r 3).ok :=
  Job.join _ 1 check_llllrl check_llllrr

theorem check_llll : ((((extended.l 0).l 2).l 1).l 0).ok :=
  Job.join _ 3 check_lllll check_llllr

theorem check_lllrrl : ((((((extended.l 0).l 2).l 1).r 0).r 3).l 1).ok :=
  Job.join _ 0 check_lllrrll check_lllrrlr

theorem check_lllrr : (((((extended.l 0).l 2).l 1).r 0).r 3).ok :=
  Job.join _ 1 check_lllrrl check_lllrrr

theorem check_lllr : ((((extended.l 0).l 2).l 1).r 0).ok :=
  Job.join _ 3 check_lllrl check_lllrr

theorem check_lll : (((extended.l 0).l 2).l 1).ok :=
  Job.join _ 0 check_llll check_lllr

theorem check_llrlrlllrllrll : ((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).l 3).ok :=
  Job.join _ 4 check_llrlrlllrllrlll check_llrlrlllrllrllr

theorem check_llrlrlllrllrl : (((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).l 1).ok :=
  Job.join _ 3 check_llrlrlllrllrll check_llrlrlllrllrlr

theorem check_llrlrlllrllr : ((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).r 0).ok :=
  Job.join _ 1 check_llrlrlllrllrl check_llrlrlllrllrr

theorem check_llrlrlllrll : (((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).l 1).ok :=
  Job.join _ 0 check_llrlrlllrlll check_llrlrlllrllr

theorem check_llrlrlllrl : ((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).l 4).ok :=
  Job.join _ 1 check_llrlrlllrll check_llrlrlllrlr

theorem check_llrlrlllr : (((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).r 2).ok :=
  Job.join _ 4 check_llrlrlllrl check_llrlrlllrr

theorem check_llrlrlll : ((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).l 3).ok :=
  Job.join _ 2 check_llrlrllll check_llrlrlllr

theorem check_llrlrll : (((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).l 0).ok :=
  Job.join _ 3 check_llrlrlll check_llrlrllr

theorem check_llrlrlrlrllrlllll : (((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).r 0).l 3).r 2).l 4).l 1).r 2).l 1).l 3).l 4).l 0).l 2).ok :=
  Job.join _ 4 check_llrlrlrlrllrllllll check_llrlrlrlrllrlllllr

theorem check_llrlrlrlrllrllll : ((((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).r 0).l 3).r 2).l 4).l 1).r 2).l 1).l 3).l 4).l 0).ok :=
  Job.join _ 2 check_llrlrlrlrllrlllll check_llrlrlrlrllrllllr

theorem check_llrlrlrlrllrlll : (((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).r 0).l 3).r 2).l 4).l 1).r 2).l 1).l 3).l 4).ok :=
  Job.join _ 0 check_llrlrlrlrllrllll check_llrlrlrlrllrlllr

theorem check_llrlrlrlrllrll : ((((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).r 0).l 3).r 2).l 4).l 1).r 2).l 1).l 3).ok :=
  Job.join _ 4 check_llrlrlrlrllrlll check_llrlrlrlrllrllr

theorem check_llrlrlrlrllrl : (((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).r 0).l 3).r 2).l 4).l 1).r 2).l 1).ok :=
  Job.join _ 3 check_llrlrlrlrllrll check_llrlrlrlrllrlr

theorem check_llrlrlrlrllr : ((((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).r 0).l 3).r 2).l 4).l 1).r 2).ok :=
  Job.join _ 1 check_llrlrlrlrllrl check_llrlrlrlrllrr

theorem check_llrlrlrlrll : (((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).r 0).l 3).r 2).l 4).l 1).ok :=
  Job.join _ 2 check_llrlrlrlrlll check_llrlrlrlrllr

theorem check_llrlrlrlrl : ((((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).r 0).l 3).r 2).l 4).ok :=
  Job.join _ 1 check_llrlrlrlrll check_llrlrlrlrlr

theorem check_llrlrlrlr : (((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).r 0).l 3).r 2).ok :=
  Job.join _ 4 check_llrlrlrlrl check_llrlrlrlrr

theorem check_llrlrlrl : ((((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).r 0).l 3).ok :=
  Job.join _ 2 check_llrlrlrll check_llrlrlrlr

theorem check_llrlrlr : (((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).r 0).ok :=
  Job.join _ 3 check_llrlrlrl check_llrlrlrr

theorem check_llrlrl : ((((((extended.l 0).l 2).r 1).l 1).r 3).l 0).ok :=
  Job.join _ 0 check_llrlrll check_llrlrlr

theorem check_llrlr : (((((extended.l 0).l 2).r 1).l 1).r 3).ok :=
  Job.join _ 0 check_llrlrl check_llrlrr

theorem check_llrl : ((((extended.l 0).l 2).r 1).l 1).ok :=
  Job.join _ 3 check_llrll check_llrlr

theorem check_llr : (((extended.l 0).l 2).r 1).ok :=
  Job.join _ 1 check_llrl check_llrr

theorem check_ll : ((extended.l 0).l 2).ok :=
  Job.join _ 1 check_lll check_llr

theorem check_l : (extended.l 0).ok :=
  Job.join _ 2 check_ll check_lr

theorem check_root : extended.ok :=
  Job.join _ 0 check_l check_r

end StatePeaks.Proof.CorrectionProof.LowTree
