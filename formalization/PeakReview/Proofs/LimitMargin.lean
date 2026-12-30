module

public import PeakReview.Proofs.ParameterCut

/-! At all reached inputs of the second middle domain the upper end of the parameter stays away from one half. The minimum norm cut cannot remove a protected lower margin on the smaller arm. -/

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


theorem reached_high (hi : i.val/8 = 2) (hc : Reached i c) : N₀/2 + 10 ≤ (c 8).hi := by
  induction hc with
  | root =>
    change N₀/2 + 10 ≤ (termQ (i.val/8)).hi
    rw [hi];decide
  | @cut c y u j h he hy hw ih =>
    by_cases hj : j = 8
    · subst j
      have ht := cutQ hy hw
      have hh := (frameQ (.inr hi) (reached (.cut h he hy hw)).1).1
      unfold length at ht
      omega
    obtain ⟨_,_,_,_,_,_,g⟩ := trace he
    obtain ⟨_,hh⟩ := g.start
    have ht := (at_start (.inr hi) hh).fixed
    rw [hy.other _ (Ne.symm hj)]
    unfold span at ht
    rw [ite_eq_left hi,ite_eq_left hi] at ht
    omega

theorem norm_gap (_hi : middle i) (hc : Reached i c) :
    norm i (c 8) ≤ large i - 5 := by
  unfold norm large
  split
  next he =>
    have hh := reached_high he hc
    apply floor_le_of (by unfold tScale at *;omega)
    have hf := mul_le_mul_of_nonneg_left hh (by decide : 0 ≤ 2*N₀-4-5)
    exact le_trans (by decide) hf
  decide

theorem Trace.inside (h : Trace i c y P Q R A B r) (ht : subcell y t) :
    ∀ s, Bound (item s t) (arm s P) := by
  intro s
  apply Bound.up _ (arm_sub (h.first.within.trans h.second.cuts.within) s)
  rw [h.finish]
  exact ⟨(ht _).1,(ht _).2.1.trans (ht _).2.2⟩

theorem norm_keep {p : Ray} (h : Bound x (arm s (minNormI p a)))
    (h' : Bound w (arm (!s) (minNormI p a))) (hc : x ≤ w ∨ a ≤ x-5)
    (hx : (arm s p).lo ≤ x-5) :
    (arm s (minNormI p a)).lo ≤ x-5 := by
  cases s <;> simp only [Bool.not_true,Bool.not_false,arm,minNormI,Bool.cond_true,
    Bool.cond_false,Bound] at *
  all_goals
    split at h <;> split at h' <;>
      split <;> (try simp only [raiseI] at *) <;> omega

theorem norm_hi {p : Ray} (s : Bool) (a : ℤ) :
    (arm s (minNormI p a)).hi = (arm s p).hi := by
  cases s <;> simp only [arm,Bool.cond_true,Bool.cond_false,minNormI] <;> split <;> rfl

theorem limit_lo (s : Bool) (p : Ray) (a : ℤ) :
    (arm s (limitRay p a)).lo = (arm s p).lo := by cases s <;> rfl

theorem limit_hi (s : Bool) (p : Ray) (a : ℤ) :
    (arm s (limitRay p a)).hi = min (arm s p).hi a := by cases s <;> rfl

def Eligible (i : Fin 32) (s : Bool) (t : Cell 9) :=
  item s t ≤ item (!s) t ∨ large i ≤ item s t

theorem Trace.keepLo (h : Trace i c y P Q R A B r) (hi : middle i) (hc : Reached i c)
    (ht : subcell y t) (ha : Eligible i s t) (hl : (c (coord s)).lo ≤ item s t - 5) :
    (arm s P).lo ≤ item s t - 5 := by
  obtain ⟨_,he⟩ := h.start
  have e := (at_start hi he).top
  have hb := h.inside ht
  rw [e] at hb ⊢
  apply norm_keep (hb s) (hb (!s))
  · unfold Eligible at ha
    have := norm_gap hi hc
    omega
  rw [limit_lo,arm_init]
  exact hl

theorem Trace.keepHi (h : Trace i c y P Q R A B r) (hi : middle i) (s : Bool) :
    (arm s P).hi = min (c (coord s)).hi (cap i (c 8)) := by
  obtain ⟨_,he⟩ := h.start
  rw [(at_start hi he).top,norm_hi,limit_hi,arm_init]

theorem Trace.final_cap (h : Trace i c y P Q R A B r) (hi : middle i) (s : Bool) :
    (y (coord s)).hi ≤ cap i (y 8) := by
  obtain ⟨_,he⟩ := h.start
  have hh := (arm_sub (h.first.within.trans h.second.cuts.within) s).2
  rw [h.keepHi hi s,h.finish] at hh
  rw [cap,(at_start hi he).fixed]
  exact hh.trans (min_le_right ..)

