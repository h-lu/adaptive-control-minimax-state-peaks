module

public import PeakReview.Proofs.SecBatch.N71
public import PeakReview.Proofs.SecBatch.N10
public import PeakReview.Proofs.SecBatch.N55_3

/-! Exhaust the four families, all three orientations, all three zones and both row labels. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

set_option maxHeartbeats 1000000 in
theorem sectionTrees : Claim.sectionTrees := by
  rintro ⟨f,o,z,i⟩
  cases f <;> cases o <;> fin_cases z <;> fin_cases i
  · exact key00
  · exact key01
  · exact key02
  · exact key03
  · exact key04
  · exact key05
  · exact key06
  · exact key07
  · exact key08
  · exact key09
  · exact key10
  · exact key11
  · exact key12
  · exact key13
  · exact key14
  · exact key15
  · exact key16
  · exact key17
  · exact key18
  · exact key19
  · exact key20
  · exact key21
  · exact key22
  · exact key23
  · exact key24
  · exact key25
  · exact key26
  · exact key27
  · exact key28
  · exact key29
  · exact key30
  · exact key31
  · exact key32
  · exact key33
  · exact key34
  · exact key35
  · exact key36
  · exact key37
  · exact key38
  · exact key39
  · exact key40
  · exact key41
  · exact key42
  · exact key43
  · exact key44
  · exact key45
  · exact key46
  · exact key47
  · exact key48
  · exact key49
  · exact key50
  · exact key51
  · exact key52
  · exact key53
  · exact key54
  · exact key55
  · exact key56
  · exact key57
  · exact key58
  · exact key59
  · exact key60
  · exact key61
  · exact key62
  · exact key63
  · exact key64
  · exact key65
  · exact key66
  · exact key67
  · exact key68
  · exact key69
  · exact key70
  · exact key71
