module

public import PeakReview.Proofs.TerminalHistory

/-! Extracting simultaneous guards from an open terminal contraction. No trajectory or real counterexample is assumed in these lemmas. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Depth

open Check E7

local notation "N₀" => tScale
variable {i : Fin 32} {c t : Cell 9} {u : E7.Last} {d : ℕ} {s : E7.Stage}
  {P Q T P' Q' T' : Ray} {A B Z : ZI}


def current (u : E7.Last) : Cell 9 :=
  cell9 u.S.w.z u.S.w.v u.x u.S.w.a u.S.w.b u.S.q

structure Passed (u : E7.Last) (t : Cell 9) : Prop where
  hr : u.S.r ≤ u.h
  j0 : 0 ≤ u.j
  hs : u.s ≤ u.S.q2
  xz : ordered u.xz
  xv : ordered u.xv
  last : !u.test u.F₃ u.G₃
  reverse : u.backward = some t

theorem extractPass (he : u.finish = some t) : Passed u t := by
  dsimp only [Last.finish] at he
  obtain ⟨⟨hr,hj,hs⟩,he⟩ := keepGuard.mp he
  obtain ⟨hd,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨hl,he⟩ := keepGuard.mp he
  obtain ⟨hxz,hxv⟩ := Bool.and_eq_true_iff.mp hd
  exact ⟨hr,hj,hs,hxz,hxv,hl,he⟩

theorem sameQ (he : Passed u t) : t 8 = u.S.q := by
  have hh := he.reverse
  dsimp only [Last.backward,reverseCuts] at hh
  obtain ⟨_,hh⟩ := keepGuard.mp hh
  obtain ⟨⟨x,a₁,b₁⟩,_,hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨v,a₂,b₂⟩,_,hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨⟨z,a₃,b₃⟩,_,hh⟩ := Option.bind_eq_some_iff.mp hh
  rw [Option.pure_def,Option.some.injEq] at hh
  subst t
  rfl

structure Sample (u : E7.Last) (t : Cell 9) : Prop extends Passed u t where
  gm : u.S.w.g ≤ u.S.w.m
  n0 : 0 ≤ u.S.w.n₂
  rq : u.S.r ≤ u.S.q.hi
  vz : ordered u.S.vz
  ox : rayOK u.x
  hdef : u.h = u.S.width₁ u.x
  jdef : u.j = u.S.width₂ u.x
  sdef : u.s = u.S.projX u.x
  star : u.x.x.hi ≤ u.S.one.star+u.S.q.hi-3*u.S.r/2
  first : u.x.x.hi ≤ u.S.one.first+u.S.q.hi-2*u.S.r
  second : u.x.y.hi ≤ u.S.one.second+u.S.q.hi

theorem takeSample (he : s.next T = some t) :
    ∃ u, Sample u t ∧ u.S = s ∧ raySub T u.x := by
  dsimp only [Stage.next] at he
  obtain ⟨⟨hg,hn,hr⟩,he⟩ := keepGuard.mp he
  obtain ⟨hd,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨ho,he⟩ := keepGuard.mp he
  have hs : raySub T (s.capX T) := by
    refine ⟨?_,sub.cap ..,rfl⟩
    dsimp only [Stage.capX,Stage.firstCap]
    apply sub.trans _ (sub.cap ..)
    split
    · exact sub.refl _
    exact sub.cap ..
  refine ⟨s.final (s.capX T),⟨extractPass he,hg,hn,hr,hd,ho,rfl,rfl,rfl,?_,?_,?_⟩,rfl,hs⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
  exact min_le_right _ _


def limitV (w : E7.Base) :=
  if w.d=2 then N₀+roundUp (w.A*w.z.x.hi+w.B*w.z.y.hi) N₀-3*w.g/2
  else N₀+roundUp ((N₀-w.a.lo)*w.z.x.hi+(N₀-w.b.lo)*w.z.y.hi) N₀-w.g

structure Slice (u : E7.Last) (t : Cell 9) : Prop extends Sample u t where
  zproj : u.S.w.g = projZ u.S.w.z u.S.w.a u.S.w.b
  vproj : u.S.r = projV u.S.w.v u.S.w.a u.S.w.b u.S.q
  ov : rayOK u.S.w.v
  vmax : u.S.w.v.x.hi ≤ limitV u.S.w
  wmax : u.S.w.v.y.hi ≤ u.S.w.top

theorem takeSlice (he : advance d P Q T A B Z = some t) :
    ∃ u, Slice u t ∧ u.S.w.d = d ∧ u.S.w.z = P ∧ raySub Q u.S.w.v ∧
      raySub T u.x ∧ u.S.w.a = A ∧ u.S.w.b = B ∧ u.S.q = Z := by
  dsimp only [advance] at he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨ho,he⟩ := keepGuard.mp he
  obtain ⟨u,hu,hs,hx⟩ := takeSample he
  refine ⟨u,⟨hu,?_,?_,?_,?_,?_⟩,?_,?_,?_,hx,?_,?_,?_⟩
  all_goals rw [hs]
  · exact ho
  · exact min_le_right _ _
  · exact min_le_right _ _
  exact ⟨sub.cap ..,sub.cap ..,rfl⟩

structure Forward (u : E7.Last) (t : Cell 9) : Prop extends Slice u t where
  oz : rayOK u.S.w.z
  oa : ordered u.S.w.a
  ob : ordered u.S.w.b

theorem takeForward (he : project d P Q T A B Z = some t) :
    ∃ u, Forward u t ∧ u.S.w.d = d ∧ raySub P u.S.w.z ∧ raySub Q u.S.w.v ∧
      raySub (minNormI T Z.lo) u.x ∧ rayOK (minNormI T Z.lo) ∧
      sub A u.S.w.a ∧ sub B u.S.w.b ∧ u.S.q = Z := by
  dsimp only [project] at he
  obtain ⟨ho,he⟩ := keepGuard.mp he
  obtain ⟨⟨z,a₁,b₁⟩,hz,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨v,a₂,b₂⟩,hv,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨x,a₃,b₃⟩,hx,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨u,hu,hd,he,sv,sx,ha,hb,hq⟩ := takeSlice he
  obtain ⟨sz,sa₁,sb₁,oz,_⟩ := subContract hz
  obtain ⟨sv',sa₂,sb₂,_⟩ := subContract hv
  obtain ⟨sx',sa₃,sb₃,_,oa,ob⟩ := subContract hx
  dsimp only at he ha hb
  subst z a₃ b₃
  exact ⟨u,⟨hu,oz,oa,ob⟩,hd,sz,sv'.trans sv,sx'.trans sx,ho, (sa₁.trans sa₂).trans sa₃,
    (sb₁.trans sb₂).trans sb₃,hq⟩


/-- Every field of the last two rows is still inside the input. The time of
the projection samples is encoded separately in the inherited fields. -/
structure Live (i : Fin 32) (c t : Cell 9) (u : E7.Last) : Prop extends Forward u t where
  mode : u.S.w.d = i.val / 8
  start : ∃ p q, termStart (i.val/8) (initZ i c) (initV i c) (c 8) = some (p,q,u.S.q) ∧
    raySub p u.S.w.z ∧ raySub q u.S.w.v
  sx : rayOK (minNormI (initX i c) u.S.q.lo)
  zs : raySub (initZ i c) u.S.w.z
  vs : raySub (initV i c) u.S.w.v
  xs : raySub (initX i c) u.x
  sa : sub (c 6) u.S.w.a
  sb : sub (c 7) u.S.w.b
  sq : sub (c 8) u.S.q
  oq : ordered u.S.q

theorem live (he : termContract i c = some t) : ∃ u, Live i c t u := by
  rw [agree] at he
  dsimp only [run] at he
  obtain ⟨⟨z,v,q⟩,hs,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨hz,hv,hq,oq⟩ := subStart hs
  obtain ⟨u,hu,hd,sz,sv,sx,hx,ha,hb,hh⟩ := takeForward he
  dsimp only at hh
  subst q
  exact ⟨u,hu,hd,⟨z,v,hs,sz,sv⟩,hx,hz.trans sz,hv.trans sv,(subNorm ..).trans sx,ha,hb,hq,oq⟩

theorem Live.within (h : Live i c t u) : subcell c (current u) := by
  have he := subWith (sub9 h.zs h.vs h.xs h.sa h.sb h.sq) (ordered9 h.oz h.ov h.ox h.oa h.ob h.oq)
  rw [repack] at he
  exact he

theorem Live.q_eq (h : Live i c t u) : t 8 = u.S.q := sameQ h.toPassed

theorem Live.below (h : Live i c t u) : subcell (current u) t :=
  subReverse h.oq h.reverse

