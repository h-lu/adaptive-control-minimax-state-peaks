module

public import PeakReview.Proofs.StartSafe

/-! Proposition 4.3 for the literal causal law with a single initial override. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

namespace Start

variable {U V : ℝ} {B C : Rows 2}

def law (D : ℝ) (u : Point) : Policy 2 := fromRule fun o x =>
  if o = [] then u else onRows (posterior (prior 2 D) o) coefficients x

theorem zero (D : ℝ) (u : Point) : law D u [0] = u := by rw [law,compile];rfl

variable {A : Plant 2} {W : Noise 2}

theorem later (u : Point) (ha : fits (prior 2 D) A) (hw : legal W) (k : ℕ) :
    let K := law D u
    command K A W (k+1) = coefficients (info D K A W (k+1)) (state K A W 0 (k+1)) := by
  let K := law D u
  have hn : past K (path K A W 0 (k+1)) ≠ [] := by
    intro he
    have := congrArg List.length he
    simp [past] at this
  have hp := pop_of_fits (fits_path K 0 ha hw (k+1))
  dsimp only [command]
  unfold law
  rw [compile]
  split
  · rename_i he;exact (hn he).elim
  exact ite_eq_left hp

theorem info_band {k : ℕ} (hD : 0 < D) (ha : fits (prior 2 D) A) (hw : legal W)
    (hc : command K A W k = coefficients (info D K A W k) (state K A W 0 k)) :
    Band D (info D K A W k) (info D K A W (k+1)) (state K A W 0 k) (state K A W 0 (k+1)) := by
  refine ⟨hD,info_good hD.le K ha hw _,info_good hD.le K ha hw _,?_,?_⟩
  · intro i j
    exact Set.image_mono (info_sub (Nat.le_succ k) i)
  intro i p hp
  rw [info_succ,hc] at hp
  have hr := hp.2
  rw [abs_sub_comm,Pi.sub_apply,coefficients,sub_neg_eq_add] at hr
  rw [sub_dotProduct,sub_sub_eq_add_sub]
  exact hr

theorem initial (hD : 0 < D) (hd : D < 1/2) (hu : allowedFirst D u) (hw : ‖w‖ ≤ 1) :
    ∃ H, Budget D H ∧ ‖u+w‖ ≤ H ∧ ∀ i, |(u+w) i| ≤ 1 ∨ |(u+w) (other i)| ≤ 1 := by
  rcases hu with h|⟨_,i,β,rfl,hb⟩
  · exact (hD.ne' h.1).elim
  have he : ‖β • axis i‖ ≤ |β| := by
    rw [norm_iff (abs_nonneg _)]
    intro j
    unfold axis
    simp only [Pi.smul_apply,smul_eq_mul]
    split <;> simp
  obtain ⟨hh,hg⟩ := le_min_iff.mp hb
  rw [max_eq_left (by linarith : 0 ≤ 1-2*D),le_div_iff₀ (by positivity : 0 < 3*D)] at hg
  refine ⟨1+|β|,⟨hD,hd,le_add_of_nonneg_right (abs_nonneg _),by linarith,by linarith⟩,
    (norm_add_le _ _).trans (by linarith),?_⟩
  have hl : |(β • axis i+w) (other i)| ≤ 1 := by
    simpa [axis] using (norm_iff zero_le_one).mp hw (other i)
  intro j
  rcases cases i j with rfl|rfl
  · exact .inr hl
  exact .inl hl

theorem limit (hD : 0 < D) (hd : D < 1/2) (hu : allowedFirst D u) :
    peak D (law D u) ≤ ENNReal.ofReal (P D) := by
  apply peak_le
  intro A ha w hw t
  cases t with
  | zero => rw [state_zero,norm_zero];exact (P_pos hD.le).le
  | succ t =>
    obtain ⟨H,h,hs,hm⟩ := initial hD hd hu (hw 0)
    let K := law D u
    let F := fun t => info D K A w (t+1)
    let X := fun t => state K A w 0 (t+1)
    have he : X 0 = u+w 0 := by
      change state (law D u) A w 0 1 = _
      rw [first_step,zero]
    have hb (j) : Band D (F j) (F (j+1)) (X j) (X (j+1)) :=
      info_band hD ha hw (later u ha hw j)
    exact (trajectory h (by rw [he];exact hs) (by rw [he];exact hm) hb t).1

theorem start : Claim.start := by
  intro D hD hd u hu
  have hl : ENNReal.ofReal (P D) ≤ through D (law D u) 3 := (V_lb hD.le).trans (value_le_cost _)
  have hh := limit hD hd hu
  exact ⟨le_antisymm (cost_le_all.trans hh) hl,le_antisymm hh (hl.trans cost_le_all)⟩

