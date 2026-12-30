module

public import PeakReview.Proofs.LiftForce

/-! Transporting the nested adversarial choices through permutations and coordinate signs. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower

variable {D R q r : ℝ} {F G : Rows n} {x u : Vec n} {t : ℕ}

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def view (e : Perm n) (s x : Vec n) : Vec n := fun i => s i * x (e i)
def back (e : Perm n) (s x : Vec n) : Vec n := fun i => s (e.symm i) * x (e.symm i)
def row (e : Perm n) (s v : Vec n) (i : Fin n) (p : Vec n) := v i • back e s p

variable {e : Perm n} {s v : Vec n}

theorem view_back (e : Perm n) (hs : ∀ i, |s i| = 1) (x : Vec n) :
    view e s (back e s x) = x := by
  ext i
  simp only [view,back,Equiv.symm_apply_apply]
  rw [←mul_assoc,←sq,←sq_abs,hs,one_pow,one_mul]

theorem row_dot (e : Perm n) (s v p x : Vec n) (i : Fin n) :
    row e s v i p ⬝ᵥ x = v i * (p ⬝ᵥ view e s x) := by
  rw [row,smul_dotProduct,smul_eq_mul]
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ fun j => by simp [view,back];ring

theorem row_swap (e : Perm n) (hc : ∀ i j, v i * s j = s i * v j) (i : Fin n) (p : Vec n) :
    row e s v i p = row e v s i p := by
  ext j
  simp only [row,back,Pi.smul_apply,smul_eq_mul,←mul_assoc,hc]

def morph (e : Perm n) (s v : Vec n) (F G : Rows n) :=
  ∀ i, ∀ p ∈ G i, row e s v i p ∈ F (e i)

theorem morph_prior (e : Perm n) (hs : ∀ i, |s i| = 1) (hv : ∀ i, |v i| = 1) :
    morph e s v (prior n D) (prior n D) := by
  intro i p hp j
  simpa [row,back,abs_mul,hs,hv] using hp (e.symm j)

theorem morph_cut (hv : ∀ i, |v i| = 1)
    (hc : ∀ i j, v i * s j = s i * v j)
    (h : morph e s v F G) (x u z : Vec n) (r : ℝ) :
    morph e v s (cut F x (back e v z-u) r)
      (cut G (view e s x) (z-view e v u) r) := by
  intro i p hp
  rw [←row_swap e hc]
  refine ⟨h i p hp.1,?_⟩
  have he : row e s v i p ⬝ᵥ x - (back e v z-u) (e i) =
      v i * (p ⬝ᵥ view e s x - (z-view e v u) i) := by
    have hi : v i * v i = 1 := by rw [←sq,←sq_abs,hv,one_pow]
    rw [row_dot]
    simp only [Pi.sub_apply,back,Equiv.symm_apply_apply]
    change _ = v i * (_ - (z i - v i * u (e i)))
    linear_combination -(u (e i)) * hi
  rw [he,abs_mul,hv,one_mul]
  exact hp.2

theorem transport (hs : ∀ i, |s i| = 1) (hv : ∀ i, |v i| = 1)
    (hc : ∀ i j, v i * s j = s i * v j)
    (hm : morph e s v F G) (h : force q R t r G (view e s x)) : force q R t r F x := by
  induction t generalizing r F G x s v with
  | zero =>
    obtain ⟨hf,i,d,⟨a,ha,b,hb,hd⟩,he⟩ : separated R G (view e s x) := h
    refine ⟨?_,e i,row e s v i d,⟨_,hm i a ha,_,hm i b hb,?_⟩,?_⟩
    · intro j
      obtain ⟨l,rfl⟩ := e.surjective j
      obtain ⟨p,hp⟩ := hf l
      exact ⟨_,hm l p hp⟩
    · ext j
      simp only [hd,row,back,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    rw [row_dot,abs_mul,hv,one_mul]
    exact he
  | succ t ih =>
    intro u
    obtain ⟨z,hz⟩ := h (view e v u)
    refine ⟨back e v z,ih hv hs (fun i j => (hc i j).symm)
      (morph_cut hv hc hm x u z r) ?_⟩
    rw [view_back e hv]
    exact hz

theorem reply_perm (e : Perm n) {a : ℝ} (ha : |a| = 1)
    (h : reply q R t r (prior n 1) (x ∘ e) (fun i => a * u (e i))) :
    reply q R t r (prior n 1) x u := by
  let s : Vec n := fun _ => 1
  let v : Vec n := fun _ => a
  have hs : ∀ i, |s i| = 1 := fun _ => abs_one
  have hv : ∀ i, |v i| = 1 := fun _ => ha
  have hc : ∀ i j, v i*s j = s i*v j := by simp [v,s]
  rw [show x ∘ e = view e s x by ext;simp [view,s]] at h
  obtain ⟨z,hz⟩ := h
  refine ⟨back e v z,transport hv hs (fun i j => (hc i j).symm)
    (morph_cut hv hc (morph_prior e hs hv) x u z r) ?_⟩
  rw [view_back e hv]
  exact hz


def demand (q R : ℝ) (t : ℕ) (u : Vec n) :=
  ∃ x, ‖x-u‖ ≤ 1 ∧ force q R t q (prior n 1) x

theorem demand_view (e : Perm n) (hs : ∀ i, |s i| = 1)
    (h : demand q R t (view e s u)) : demand q R t u := by
  obtain ⟨x,hx,hf⟩ := h
  refine ⟨back e s x,?_,transport hs hs (fun _ _ => rfl) (morph_prior e hs hs) ?_⟩
  · rw [norm_iff zero_le_one] at hx ⊢
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    have hi : s i * s i = 1 := by rw [←sq,←sq_abs,hs,one_pow]
    simpa only [abs_mul,hs,one_mul,mul_sub,←mul_assoc,hi,Pi.sub_apply,view,back,
      Equiv.symm_apply_apply] using
      (show |s i * ((x-view e s u) i)| ≤ 1 by rw [abs_mul,hs,one_mul];exact hx i)
  rw [view_back e hs]
  exact hf

theorem decreasing (u : Vec n) : ∃ e : Perm n, Antitone (u ∘ e) :=
  ⟨Fin.revPerm.trans (Tuple.sort u),fun _ _ h => Tuple.monotone_sort u (Fin.rev_le_rev.mpr h)⟩

theorem demand_sorted (u : Vec n)
    (h : ∀ v : Vec n, Antitone v → (∀ i, 0 ≤ v i) → (∀ i, v i ≤ ‖u‖) →
      demand q R t v) : demand q R t u := by
  obtain ⟨e,he⟩ := decreasing (fun i => |u i|)
  let s : Vec n := fun i => outwardUnit (u (e i))
  apply demand_view e (show ∀ i, |s i| = 1 from fun i => outward_abs _)
  rw [show view e s u = (fun i => |u i|) ∘ e by ext;exact outward_mul _]
  exact h _ he (fun _ => abs_nonneg _) (fun i => abs_coord _ _)

