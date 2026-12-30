module

public import PeakReview.Proofs.PrimitiveSubs

/-! The reverse pass maps any surviving input to ordered intervals contained in that input, even for an input without a physical trajectory. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Depth

open Check

open E7

variable {P Q T P' Q' T' : Ray} {X Y Z X' Y' Z' : ZI} {N r g : ℤ} {D : ℕ} {c : Cell 9}

theorem subWith {a b : Cell n} (h : ∀ i, sub (a i) (b i)) (ho : ∀ i, ordered (b i)) :
    subcell a b :=
  fun i => ⟨(h i).1,of_decide_eq_true (ho i),(h i).2⟩

theorem extend {a b t : Cell n} (h : ∀ i, sub (a i) (b i)) (hs : subcell b t) : subcell a t :=
  fun i => ⟨(h i).1.trans (hs i).1,(hs i).2.1,(hs i).2.2.trans (h i).2⟩

theorem ordered9 (hz : rayOK P) (hv : rayOK Q) (hx : rayOK T)
    (ha : ordered X) (hb : ordered Y) (hq : ordered Z) :
    ∀ i, ordered (cell9 P Q T X Y Z i) := by
  simp only [rayOK,Bool.and_eq_true] at hz hv hx
  intro i
  fin_cases i
  · exact hz.1
  · exact hz.2
  · exact hv.1
  · exact hv.2
  · exact hx.1
  · exact hx.2
  · exact ha
  · exact hb
  exact hq

theorem subReverse {s F G q2 h m : ℤ} (hq : ordered Z)
    (he : reverseCuts P Q T X Y Z s F G q2 h m = some c) :
    subcell (cell9 P Q T X Y Z) c := by
  dsimp only [reverseCuts] at he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨⟨x,a₁,b₁⟩,hx,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨v,a₂,b₂⟩,hv,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨z,a₃,b₃⟩,hz,he⟩ := Option.bind_eq_some_iff.mp he
  rw [Option.pure_def,Option.some.injEq] at he
  subst c
  obtain ⟨sx,sa₁,sb₁,ox,_⟩ := subContract hx
  obtain ⟨sv,sa₂,sb₂,ov,_⟩ := subContract hv
  obtain ⟨sz,sa₃,sb₃,oz,oa,ob⟩ := subContract hz
  have sa : sub X a₁ := by
    refine sub.trans ?_ sa₁
    split
    · exact sub.raise ..
    exact sub.refl _
  have sb : sub Y b₁ := (sub.raise ..).trans sb₁
  exact subWith (sub9 sz sv sx ((sa.trans sa₂).trans sa₃)
    ((sb.trans sb₂).trans sb₃) (sub.refl _)) (ordered9 oz ov ox oa ob hq)

theorem subLast {u : E7.Last} (hq : ordered u.S.q) (he : u.finish = some c) :
    subcell (cell9 u.S.w.z u.S.w.v u.x u.S.w.a u.S.w.b u.S.q) c := by
  dsimp only [E7.Last.finish] at he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  exact subReverse hq he

theorem subStage {s : E7.Stage} (hq : ordered s.q) (he : s.next T = some c) :
    subcell (cell9 s.w.z s.w.v T s.w.a s.w.b s.q) c := by
  dsimp only [E7.Stage.next] at he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  have hs : raySub T (s.capX T) := by
    refine ⟨?_,sub.cap ..,rfl⟩
    dsimp only [E7.Stage.capX,E7.Stage.firstCap]
    apply sub.trans _ (sub.cap ..)
    split
    · exact sub.refl _
    exact sub.cap ..
  exact extend (sub9 (raySub.refl _) (raySub.refl _) hs (sub.refl _) (sub.refl _)
    (sub.refl _)) (subLast (u := s.final (s.capX T)) hq he)

