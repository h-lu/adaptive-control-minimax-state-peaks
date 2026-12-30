module

public import PeakReview.Proofs.Powers

/-! Common exponent and coefficient bounds for the entire four-variable table. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

namespace Pack

variable {B : ℕ} {w : Expn n} {l : List (TermZ n)} {k : ℕ}

namespace Table

def limits : Expn 4 := ![3,6,2,2]
def pair (k : PlusKey) (x b : SP 4) : SP 4 × SP 4 :=
  if k.short then ((if k.branch then 1+x else x),2)
  else if k.test = 3 then ((if k.branch then 1+b*x else x),1+b) else (x,1)

theorem pair_bounds (k : PlusKey) :
    let x : SP 4 := SP.coord 0
    let b : SP 4 := SP.coord 1
    Box (pair k x b).1 ![1,1,0,0] 2 ∧ Box (pair k x b).2 ![0,1,0,0] 2 := by
  have hx := Box.coord (0 : Fin 4)
  have hb := Box.coord (1 : Fin 4)
  have h₁ := Box.num (n := 4) 1
  have h₂ := Box.num (n := 4) 2
  dsimp only [pair]
  split
  · constructor
    · split
      · exact (h₁.add hx).mono (by intro i; fin_cases i <;> decide) le_rfl
      exact hx.mono (by intro i;fin_cases i <;> decide) (by decide)
    exact h₂.mono (by intro i;fin_cases i <;> decide) le_rfl
  split
  · constructor
    · split
      · exact (h₁.add (hb.mul hx)).mono (by intro i; fin_cases i <;> decide) le_rfl
      exact hx.mono (by intro i;fin_cases i <;> decide) (by decide)
    exact (h₁.add hb).mono (by intro i;fin_cases i <;> decide) le_rfl
  exact ⟨hx.mono (by intro i;fin_cases i <;> decide) (by decide),
    h₁.mono (by intro i;fin_cases i <;> decide) (by decide)⟩

def raw (k : PlusKey) (b A t : SP 4) : SP 4 :=
  ![-t,0,b*A,if k.short then 2*(b*A)-b*t else A*(1+b)-t] k.test

theorem raw_bound (k : PlusKey) {A t : SP 4}
    (ha : Box A ![1,1,0,0] 2) (ht : Box t ![0,1,0,0] 2) :
    Box (raw k (SP.coord 1) A t) ![1,2,0,0] 6 := by
  have hb := Box.coord (1 : Fin 4)
  have h := hb.mul ha
  unfold raw
  generalize k.test = j
  fin_cases j
  · exact ht.neg.mono (by intro i;fin_cases i <;> decide) (by decide)
  · exact (Box.num 0).mono (by intro i;fin_cases i <;> decide) (by decide)
  · exact h.mono (by intro i;fin_cases i <;> decide) (by decide)
  change Box (if k.short then _ else _) _ _
  split
  · exact (((Box.num 2).mul h).sub (hb.mul ht)).mono (by intro i;fin_cases i <;> decide)
      (by decide)
  exact ((ha.mul ((Box.num 1).add hb)).sub ht).mono (by intro i;fin_cases i <;> decide)
    (by decide)

def cap (k : PlusKey) (b A t r : SP 4) : SP 4 :=
  if k.short then
    (if k.test = 2 ∨ (k.test = 1 ∧ k.branch = false) then b*t-r else 2*(b*t-b*A))
  else (if k.test = 0 then 0 else b*t-r)

theorem cap_bound (k : PlusKey) {A t r : SP 4} (ha : Box A ![1,1,0,0] 2)
    (ht : Box t ![0,1,0,0] 2) (hr : Box r ![1,2,0,0] 6) :
    Box (cap k (SP.coord 1) A t r) ![1,2,0,0] 8 := by
  have hb := Box.coord (1 : Fin 4)
  have hl := hb.mul ht
  have h := (hl.sub hr).mono (f := ![1,2,0,0]) (k := 8)
    (by intro i;fin_cases i <;> decide) (by decide)
  unfold cap
  split
  · split
    · exact h
    exact ((Box.num 2).mul (hl.sub (hb.mul ha))).mono (by intro i;fin_cases i <;> decide)
      (by decide)
  split
  · exact (Box.num 0).mono (by intro i;fin_cases i <;> decide) (by decide)
  exact h


set_option maxHeartbeats 1200000 in
theorem bounded (k : PlusKey) : Box (positiveForm k) limits 2320 ∧ reduced (positiveForm k) := by
  let x : SP 4 := SP.coord 0
  let b : SP 4 := SP.coord 1
  let A := (pair k x b).1
  let t := (pair k x b).2
  let r := raw k b A t
  obtain ⟨ha,ht⟩ := pair_bounds k
  have hr := raw_bound k ha ht
  have hu : Box (if k.test = 0 ∨ (k.test = 3 ∧ k.branch = false) then -r else r)
      ![1,2,0,0] 6 := by
    split
    · exact hr.neg
    exact hr
  have hw := cap_bound k ha ht hr
  have hb := Box.coord (1 : Fin 4)
  have hH := Box.coord (2 : Fin 4)
  have hR := Box.coord (3 : Fin 4)
  have hF := hH.mul hR
  have h₁ := Box.num (n := 4) 1
  have h₂ := Box.num (n := 4) 2
  have hm : Box (if k.mPos then 1-b else b-1) ![0,1,0,0] 2 := by
    split
    · exact (h₁.sub hb).mono (by intro i;fin_cases i <;> decide) le_rfl
    exact (hb.sub h₁).mono (by intro i;fin_cases i <;> decide) le_rfl
  have he : Box (if k.ePos then (1 : SP 4) else -1) 0 1 := by
    split
    · exact h₁
    exact h₁.neg
  have hd := (hb.mul ht).sub (hb.mul ha)
  have hh := ((h₁.sub hb).mul ht).add (hd.mul hH)
  have hf := ht.sub (hd.mul hF)
  have hp := ((he.mul ht).mul ht).sub (ha.mul (((h₂.sub hb).mul ht).sub hh))
  have hq := (((h₂.sub hb).mul ht).sub hf).sub (ha.mul hm)
  have hB := hb.mul (hp.add (ha.mul hq))
  have h₀ := (((h₂.mul ht).mul ht).mul ht).sub (((hH.sub hF).mul hw).mul hB)
  have h₃ := (h₀.sub (((hb.mul hq).mul ht).mul ht)).sub (((hp.mul hm).sub (hq.mul hf)).mul hr)
  have h := h₃.sub (((hb.mul he).mul hp).mul (ht.sub hu))
  constructor
  · exact h.mono (by intro i;fin_cases i <;> decide +kernel) (by decide)
  exact reduced_sub ..
