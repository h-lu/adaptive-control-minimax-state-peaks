module

public import PeakReview.Proofs.Margin

/-! Recovering the two applications of the projection cut at Z, with their actual multipliers, signs and radii. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Pressure

open Check E7 Depth Mesh.Normal
local notation "N₀" => tScale

variable {i : Fin 32} {c t u y : Cell 9} {P Q R : Ray} {A B X Y Z C D : ZI}
  {a b x w r m lo hi : ℤ} {s f : Bool}


structure Update (P Q : Ray) (A B : ZI) (r : ℤ) : Prop where
  x : Q.x = narrowI N₀ P.x A P.y B P.pos r
  y : Q.y = narrowI N₀ P.y B Q.x A P.pos r
  sign : Q.pos = P.pos

theorem update (he : contractI N₀ P A B r = some (Q,C,D)) : Update P Q A B r := by
  dsimp only [contractI] at he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨_,he⟩ := keepGuard.mp he
  rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,_⟩ := he
  exact ⟨rfl,rfl,rfl⟩

theorem Update.within (h : Update P Q A B r) : raySub P Q :=
  ⟨h.x ▸ subNarrow ..,h.y ▸ subNarrow ..,h.sign⟩

structure Return (P Q : Ray) (A B C D : ZI) (r : ℤ) : Prop where
  cuts : Update P Q A B r
  a : sub A C
  b : sub B D

theorem backward {e F G q h : ℤ}
    (he : reverseCuts P Q R X Y Z e F G q h m = some t) :
    ∃ A B T, sub X A ∧ sub Y B ∧ Return P T A B (t 6) (t 7) m ∧
      T.x = t 0 ∧ T.y = t 1 := by
  dsimp only [reverseCuts] at he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨⟨x,a₁,b₁⟩,hx,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨v,a₂,b₂⟩,hv,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨z,a₃,b₃⟩,hz,he⟩ := Option.bind_eq_some_iff.mp he
  rw [Option.pure_def,Option.some.injEq] at he
  subst t
  obtain ⟨_,sa₁,sb₁,_⟩ := subContract hx
  obtain ⟨_,sa₂,sb₂,_⟩ := subContract hv
  obtain ⟨_,sa₃,sb₃,_⟩ := subContract hz
  have sa : sub X a₁ := by
    refine sub.trans ?_ sa₁
    split
    · exact sub.raise ..
    exact sub.refl _
  have sb : sub Y b₁ := (sub.raise ..).trans sb₁
  exact ⟨a₂,b₂,z,sa.trans sa₂,sb.trans sb₂,⟨update hz,sa₃,sb₃⟩,rfl,rfl⟩

structure Trace (i : Fin 32) (c t : Cell 9) (P Q R : Ray) (A B : ZI) (r : ℤ) : Prop where
  start : ∃ V, termStart (i.val/8) (initZ i c) (initV i c) (c 8) = some (P,V,t 8)
  first : Update P Q (c 6) (c 7) N₀
  second : Return Q R A B (t 6) (t 7) r
  a : sub (c 6) A
  b : sub (c 7) B
  x : R.x = t 0
  y : R.y = t 1
  radius : r = N₀ ∨ N₀+Q.x.hi+Q.y.hi-(t 2).lo ≤ 2*r

theorem trace (he : termContract i c = some t) : ∃ P Q R A B r, Trace i c t P Q R A B r := by
  rw [agree] at he
  dsimp only [run] at he
  obtain ⟨⟨z₀,v₀,q⟩,hs,he⟩ := Option.bind_eq_some_iff.mp he
  dsimp only [project] at he
  obtain ⟨_,he⟩ := keepGuard.mp he
  obtain ⟨⟨z,a₁,b₁⟩,hz,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨v,a₂,b₂⟩,hv,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨x,a₃,b₃⟩,hx,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨u,hu,_,ez,_,_,ea,eb,eq⟩ := takeSlice he
  obtain ⟨_,sa₁,sb₁,_⟩ := subContract hz
  obtain ⟨_,sa₂,sb₂,_⟩ := subContract hv
  obtain ⟨_,sa₃,sb₃,_⟩ := subContract hx
  dsimp only at ez ea eb
  subst z a₃ b₃ q
  obtain ⟨A,B,T,sa,sb,hr,ht₁,ht₂⟩ := backward hu.reverse
  have hv := (subReverse ((subStart hs).2.2.2) hu.reverse 2).1
  refine ⟨z₀,u.S.w.z,T,A,B,u.S.w.m,⟨v₀,?_⟩,update hz,hr,
    ((sa₁.trans sa₂).trans sa₃).trans sa,((sb₁.trans sb₂).trans sb₃).trans sb,ht₁,ht₂,?_⟩
  · rw [sameQ hu.toPassed];exact hs
  change u.S.w.v.x.lo ≤ (t 2).lo at hv
  have hh := (outward (u.S.w.top-u.S.w.v.x.lo) 2 (by decide)).2.2.2
  unfold E7.Base.m E7.Base.top at *
  omega

