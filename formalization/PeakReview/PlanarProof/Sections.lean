module

public import PeakReview.PlanarProof.Sections.N00
public import PeakReview.PlanarProof.Sections.N01
public import PeakReview.PlanarProof.Sections.N02
public import PeakReview.PlanarProof.Sections.N03
public import PeakReview.PlanarProof.Sections.N04
public import PeakReview.PlanarProof.Sections.N05
public import PeakReview.PlanarProof.Sections.N06
public import PeakReview.PlanarProof.Sections.N07
public import PeakReview.PlanarProof.Sections.N08
public import PeakReview.PlanarProof.Sections.N09
public import PeakReview.PlanarProof.Sections.N10
public import PeakReview.PlanarProof.Sections.N11
public import PeakReview.PlanarProof.Sections.N12
public import PeakReview.PlanarProof.Sections.N13
public import PeakReview.PlanarProof.Sections.N14
public import PeakReview.PlanarProof.Sections.N15
public import PeakReview.PlanarProof.Sections.N16
public import PeakReview.PlanarProof.Sections.N17
public import PeakReview.PlanarProof.Sections.N18
public import PeakReview.PlanarProof.Sections.N19
public import PeakReview.PlanarProof.Sections.N20
public import PeakReview.PlanarProof.Sections.N21
public import PeakReview.PlanarProof.Sections.N22
public import PeakReview.PlanarProof.Sections.N23
public import PeakReview.PlanarProof.Sections.N24
public import PeakReview.PlanarProof.Sections.N25
public import PeakReview.PlanarProof.Sections.N26
public import PeakReview.PlanarProof.Sections.N27
public import PeakReview.PlanarProof.Sections.N28
public import PeakReview.PlanarProof.Sections.N29
public import PeakReview.PlanarProof.Sections.N30
public import PeakReview.PlanarProof.Sections.N31
public import PeakReview.PlanarProof.Sections.N32
public import PeakReview.PlanarProof.Sections.N33
public import PeakReview.PlanarProof.Sections.N34
public import PeakReview.PlanarProof.Sections.N35
public import PeakReview.PlanarProof.Sections.N36
public import PeakReview.PlanarProof.Sections.N37
public import PeakReview.PlanarProof.Sections.N38
public import PeakReview.PlanarProof.Sections.N39
public import PeakReview.PlanarProof.Sections.N40
public import PeakReview.PlanarProof.Sections.N41
public import PeakReview.PlanarProof.Sections.N42
public import PeakReview.PlanarProof.Sections.N43
public import PeakReview.PlanarProof.Sections.N44
public import PeakReview.PlanarProof.Sections.N45
public import PeakReview.PlanarProof.Sections.N46
public import PeakReview.PlanarProof.Sections.N47
public import PeakReview.PlanarProof.Sections.N48
public import PeakReview.PlanarProof.Sections.N49
public import PeakReview.PlanarProof.Sections.N50
public import PeakReview.PlanarProof.Sections.N51
public import PeakReview.PlanarProof.Sections.N52
public import PeakReview.PlanarProof.Sections.N53
public import PeakReview.PlanarProof.Sections.N54_3
public import PeakReview.PlanarProof.Sections.N55_3
public import PeakReview.PlanarProof.Sections.N56
public import PeakReview.PlanarProof.Sections.N57
public import PeakReview.PlanarProof.Sections.N58
public import PeakReview.PlanarProof.Sections.N59
public import PeakReview.PlanarProof.Sections.N60
public import PeakReview.PlanarProof.Sections.N61
public import PeakReview.PlanarProof.Sections.N62
public import PeakReview.PlanarProof.Sections.N63
public import PeakReview.PlanarProof.Sections.N64
public import PeakReview.PlanarProof.Sections.N65
public import PeakReview.PlanarProof.Sections.N66
public import PeakReview.PlanarProof.Sections.N67
public import PeakReview.PlanarProof.Sections.N68
public import PeakReview.PlanarProof.Sections.N69
public import PeakReview.PlanarProof.Sections.N70
public import PeakReview.PlanarProof.Sections.N71

/-! Exhaust the four families, all three orientations, all three zones and both row labels. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace PlanarProof.Sections
open Sparse.Pack.Section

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

end PlanarProof.Sections
end StatePeaks.Proof
