module

public import PeakReview.Proofs.CoefficientMass

/-! Support propagation and a uniform bound for the degrees at all intermediate substitutions. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

def has (p : SP n) (P : Expn n → Prop) := ∀ a ∈ p.terms, a.2 ≠ 0 → P a.1

theorem has.mono {P Q : Expn n → Prop} (h : has p P) (h' : ∀ e, P e → Q e) :
    has p Q := fun a ha hn => h' _ (h a ha hn)

theorem has.add {P : Expn n → Prop} (hp : has p P) (hq : has q P) :
    has (p+q) P := by
  intro a ha _
  obtain ⟨b,hb,hn,he⟩ := power_source (p.terms ++ q.terms) ha
  rw [←he]
  exact (List.mem_append.mp hb).elim (fun h => hp b h hn) (fun h => hq b h hn)

theorem has.byInt {P : Expn n → Prop} (hp : has p P) (c : ℤ) :
    has (SP.byInt c p) P := by
  intro a ha hn
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact hp b hb (right_ne_zero_of_mul hn)

theorem has.neg {P : Expn n → Prop} (hp : has p P) : has (-p) P := hp.byInt (-1)

theorem has.sub {P : Expn n → Prop} (hp : has p P) (hq : has q P) :
    has (p-q) P := hp.add hq.neg

theorem has.mul {P Q R : Expn n → Prop} (hp : has p P) (hq : has q Q)
    (hr : ∀ u v, P u → Q v → R (u+v)) : has (p*q) R := by
  intro a ha _
  obtain ⟨b,hb,hn,he⟩ := power_source
    (p.terms.flatMap fun a => q.terms.map fun b => (a.1+b.1,a.2*b.2)) ha
  obtain ⟨c,hc,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
  rw [←he]
  exact hr c.1 d.1 (hp _ hc (left_ne_zero_of_mul hn)) (hq _ hd (right_ne_zero_of_mul hn))

theorem reduced_add (p q : SP n) : reduced (p+q) := reduces (p.terms ++ q.terms)
theorem reduced_sub (p q : SP n) : reduced (p-q) := reduced_add p (-q)
theorem reduced_mul (p q : SP n) : reduced (p*q) :=
  reduces (p.terms.flatMap fun a => q.terms.map fun b => (a.1+b.1,a.2*b.2))
theorem reduced_step (p : SP n) (j : Fin n) : reduced (p.bernsteinStep j) :=
  reduces (p.terms.flatMap (expand (deg j p.terms 0) j))

theorem deg_le {d k : ℕ} {j : Fin n} {l : List (TermZ n)}
    (hk : k ≤ d) (h : ∀ a ∈ l, a.1 j ≤ d) : deg j l k ≤ d := by
  induction l generalizing k with
  | nil => exact hk
  | cons a l ih =>
    rw [deg,List.foldl_cons]
    exact ih (max_le hk (h a (by simp))) fun b hb => h b (List.mem_cons_of_mem _ hb)

structure Box (p : SP n) (d : Expn n) (m : ℕ) : Prop where
  powers : has p (· ≤ d)
  size : mass p.terms ≤ m

namespace Box

variable {d f : Expn n} {m k : ℕ}

theorem mono (h : Box p d m) (hd : d ≤ f) (hm : m ≤ k) : Box p f k :=
  ⟨h.powers.mono fun _ hu => le_trans hu hd, h.size.trans hm⟩

theorem add (hp : Box p d m) (hq : Box q f k) : Box (p+q) (d ⊔ f) (m+k) :=
  ⟨((hp.mono le_sup_left le_rfl).powers.add (hq.mono le_sup_right le_rfl).powers),
    (mass_add ..).trans (Nat.add_le_add hp.size hq.size)⟩

theorem neg (hp : Box p d m) : Box (-p) d m := ⟨hp.powers.neg, (mass_neg p).le.trans hp.size⟩

theorem sub (hp : Box p d m) (hq : Box q f k) : Box (p-q) (d ⊔ f) (m+k) := hp.add hq.neg

theorem mul (hp : Box p d m) (hq : Box q f k) : Box (p*q) (d+f) (m*k) :=
  ⟨hp.powers.mul hq.powers (fun _ _ a b => add_le_add a b),
    (mass_mul ..).trans (Nat.mul_le_mul hp.size hq.size)⟩

theorem num (k : ℕ) : Box (OfNat.ofNat k : SP n) 0 k := by
  change Box (SP.const (k:ℤ)) _ _
  constructor
  · simp [has,SP.const]
  simp [mass,SP.const]

theorem coord (i : Fin n) : Box (SP.coord i) (fun j => if i = j then 1 else 0) 1 := by
  constructor
  · simp [has,SP.coord]
  simp [mass,SP.coord]

theorem terms (hp : Box p d m) (hr : reduced p) : ∀ a ∈ p.terms, a.1 ≤ d :=
  fun a h => hp.powers a h (hr.2 a h)

theorem degree_le (hp : Box p d m) (hr : reduced p) (j : Fin n) : deg j p.terms 0 ≤ d j :=
  deg_le (by omega) fun a ha => hp.terms hr a ha j

theorem step (hp : Box p d m) (hr : reduced p) (j : Fin n) :
    Box (p.bernsteinStep j) d (m * 2 ^ d j) := by
  have hd := hp.degree_le hr j
  constructor
  · intro a ha _
    obtain ⟨b,hb,_,he⟩ := power_source (p.terms.flatMap (expand (deg j p.terms 0) j)) ha
    obtain ⟨c,hc,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
    rw [←he]
    have hkj := (degree j p.terms 0).2 _ hc
    have hkd := List.mem_range.mp hk
    intro i
    by_cases h : i=j
    · subst i
      simp only [Function.update_self]
      omega
    simpa only [Function.update_of_ne h] using hp.terms hr c hc i
  exact (mass_step ..).trans (Nat.mul_le_mul hp.size (Nat.pow_le_pow_right (by decide) hd))

end Box
