module

public import PeakReview.Proofs.Dominant

/-! First actions with one large coordinate or two widely separated large coordinates. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

theorem dom_ordered (hq : 0 < q) (ha : 3 < a) (hb : b = 1 ∨ 3 < b) (hab : b+2 ≤ a)
    (h23 : |res ![a,b,1,1] u 0 2| ≤ |res ![a,b,1,1] u 0 3|)
    (h13 : b=1 → |res ![a,b,1,1] u 0 1| ≤ |res ![a,b,1,1] u 0 3|) :
    victory q ![a,b,1,1] u := by
  let s : Vec 4 := ![a,b,1,1]
  have hb' : 1 ≤ b := by rcases hb with h|h <;> linarith
  have ha' : 0 < s 0 := by change 0 < a;linarith
  have ht : total s = a+b+2 := by simp [total,s,Fin.sum_univ_four];ring
  have ht' : 6 ≤ total s := by linarith
  apply use_small (s := s) hq (by intro i;fin_cases i <;> simp [s] <;> linarith)
  intro hsm
  let p := |res s u 0 3|
  let J := |res s u 0 1| + |res s u 0 2|
  let K := p + (total s+q)
  have hp : 0 ≤ p := abs_nonneg _
  have hk : 0 < K := by unfold K;linarith
  have hJ : b=1 → J ≤ 2*p := by
    intro h
    change _ + _ ≤ 2 * |res ![a,b,1,1] u 0 3|
    unfold s
    linarith [h13 h]
  have hK : 3 < b → J < K := by
    intro h
    have hu := hsm 0 (max_dom hb' hab) 1
    have hh : 10 < total s := by linarith
    have h23' : |res s u 0 2| ≤ p := h23
    unfold J K
    linarith
  let σ := outwardUnit (res s u 0 3)
  let z := high q s u 3 σ
  have he : |res s z 0 3| = K := high_res (by decide) (by linarith) hq u
  have ho (i : Fin 4) (hi : i ≠ 3) : res s z 0 i = res s u 0 i :=
    res_other (by decide) hi _ _ _ _
  apply high_win (k := 3) hq (show |σ| = 1 from outward_abs _)
  have slots : Slots 3 0 1 2 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  refine square (A := K) (C := J) hq slots (dom_plate ha hb' hab) ?_ ?_
    (by simp [tang,axis]) (by simp [tang,axis]) (by simp [tang,axis]) ?_ ?_
  · rw [tang_eval];exact he
  · change |tang s 1 ⬝ᵥ z|+|tang s 2 ⬝ᵥ z| = _
    rw [tang_eval,tang_eval,ho 1 (by decide),ho 2 (by decide)]
  · rcases le_or_gt (8+q) K with h|h
    · exact .inl (by linarith)
    have hb1 : b = 1 := hb.resolve_right (by unfold K at h;intro h';linarith)
    right
    have h' := hJ hb1
    unfold K at *
    linarith
  rcases hb with hb|hb
  · right
    have hm (i : Fin 4) : |res s z 0 i| ≤ |res s z 0 3| := by
      rw [he]
      have hp' : p ≤ K := by unfold K;linarith
      fin_cases i
      · change |res s z 0 0| ≤ K
        rw [res_self ha',abs_zero];exact hk.le
      · rw [ho _ (by decide)];exact (h13 hb).trans hp'
      · rw [ho _ (by decide)];exact h23.trans hp'
      exact he.le
    have hpos : 0 < |res s z 0 3| := hk.trans_eq he.symm
    subst b
    exact dom_touch ha hm hpos
  exact .inl (hK hb)


theorem arrange (e : Perm 4) (hs : s ∘ e = s) (h : victory q s (u ∘ e)) :
    victory q s u := by
  apply reply_perm (x := s) e abs_one
  rw [hs,show (fun i => (1 : ℝ) * u (e i)) = u ∘ e by ext;simp]
  exact h

theorem res_perm (e : Perm 4) (hs : s ∘ e = s) (h0 : e 0 = 0) (u : Vec 4) (i : Fin 4) :
    res s (u ∘ e) 0 i = res s u 0 (e i) := by
  rw [res,res,Function.comp_apply,Function.comp_apply,h0,show s (e i) = s i from congrFun hs i]

theorem dom_force (hq : 0 < q) (ha : 3 < a) (hb : b = 1 ∨ 3 < b) (hab : b+2 ≤ a) :
    force q (target q) 3 q (prior 4 1) ![a,b,1,1] := by
  intro u
  let s : Vec 4 := ![a,b,1,1]
  let f := fun i => |res s u 0 i|
  have step (e : Perm 4) (h : s ∘ e = s) (h0 : e 0 = 0)
      (h2 : f (e 2) ≤ f (e 3)) (h1 : b=1 → f (e 1) ≤ f (e 3)) :
      victory q s u := by
    apply arrange e h
    apply dom_ordered hq ha hb hab
    · rw [res_perm e h h0,res_perm e h h0];exact h2
    intro he
    rw [res_perm e h h0,res_perm e h h0]
    exact h1 he
  by_cases h1 : b=1 ∧ f 2 ≤ f 1 ∧ f 3 ≤ f 1
  · apply step (Equiv.swap 1 3) _ rfl h1.2.1 (fun _ => h1.2.2)
    unfold s;rw [h1.1];ext i;fin_cases i <;> rfl
  rcases le_total (f 2) (f 3) with h|h
  · apply step (Equiv.refl _) rfl rfl h
    intro h'
    exact le_of_not_gt fun he => h1 ⟨h',h.trans he.le,he.le⟩
  refine step (Equiv.swap 2 3) ?_ rfl h ?_
  · ext i;fin_cases i <;> rfl
  intro h'
  exact le_of_not_gt fun he => h1 ⟨h',he.le,h.trans he.le⟩

