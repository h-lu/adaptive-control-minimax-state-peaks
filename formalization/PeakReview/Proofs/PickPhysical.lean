module

public import PeakReview.Proofs.PickPair
public import PeakReview.Proofs.ProbePair

/-! Cancel the row translations, then recover radius attainment in the actual posterior. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

variable {r : Fin 2 → Point} {x : Point} {A : Plant 2}

def nextRows (D : ℝ) (r : Fin 2 → Point) (E : Rows 2) (V W : Point) :=
  update (physical D r E) V (W-predict (physical D r E) V)

theorem remove (hp : picked D Z V E) (h : x ∈ nextRows D r E V W i) :
    ∃ f ∈ centeredCut E V (D⁻¹ • W) (1/D) i, D • (r i+f) = x := by
  have hD : 0 < D := by linarith [hp.1]
  have hg := hp.2.1 i
  have hm := (affine_eval (e := fun p => D • (r i+p)) (x := V) (y := V)
    (a := D) (b := D*(r i ⬝ᵥ V)) hg.1 hg.2.1 fun p => by
      rw [smul_dotProduct,smul_eq_mul,add_dotProduct];ring).1
  change mid (evals (physical D r E i) V) = _ at hm
  rcases h with ⟨⟨f,hf,rfl⟩,hx⟩
  refine ⟨f,⟨hf,?_⟩,rfl⟩
  rw [Pi.sub_apply,predict,hm,smul_dotProduct,smul_eq_mul,add_dotProduct] at hx
  rw [le_div_iff₀ hD,←abs_of_pos hD,←abs_mul,abs_of_pos hD,Pi.smul_apply,smul_eq_mul,dev]
  convert hx using 2
  field_simp
  ring

theorem next_compact (hp : picked D Z V E) (r : Fin 2 → Point) (W : Point) (i : Fin 2) :
    IsCompact (nextRows D r E V W i) := by
  have hc : IsCompact (physical D r E i) := (hp.2.1 i).2.1.image
    (show Continuous (fun f : Point => D • (r i+f)) by fun_prop)
  exact hc.inter_right (strip_closed _ _ _)

theorem next_bound (hall : Claim.allSections) (hp : picked D Z V E)
    (ha : fits (nextRows D r E V W) A) (i : Fin 2) :
    rad (evals (nextRows D r E V W i) W) ≤ P D-1 := by
  obtain ⟨m,u,h₁,h₂,he⟩ := (rad_greatest ⟨_,ha i⟩ (next_compact hp r W i) W).1
  obtain ⟨f,hf,he₁⟩ := remove hp h₁
  obtain ⟨g,hg,he₂⟩ := remove hp h₂
  obtain ⟨l,hl,_⟩ := remove hp (ha (other i))
  have hc : pairIn (centeredCut E V (D⁻¹ • W) (1/D) i) (Blocks.ave f g) (Blocks.gap f g) := by
    rw [pairIn,Blocks.pair_plus,Blocks.pair_minus]
    exact ⟨hf,hg⟩
  have hd : u = D • Blocks.gap f g := by
    have hh := congrArg (fun p : Point => (1/2:ℝ) • p) (congrArg₂ (·-·) he₁ he₂)
    unfold Blocks.gap
    calc u = (1/2:ℝ) • ((m+u)-(m-u)) := by module
         _ = _ := hh.symm.trans (by module)
  rw [he,hd,smul_dotProduct,smul_eq_mul]
  exact pair_peak hall hp hc ⟨l,hl⟩

theorem sections_of_all (hall : Claim.allSections) : Claim.sections := by
  intro D Z V E hp r A w ha hw
  let u := predict (physical D r E) V
  let W := A *ᵥ V + u + w
  have he : fits (nextRows D r E V W) A := by
    apply fits_update.mpr
    refine ⟨ha,?_⟩
    rw [show W-predict (physical D r E) V-A *ᵥ V = w by change A *ᵥ V+u+w-u-A *ᵥ V=w;abel]
    exact hw
  exact ⟨he,next_bound hall hp he⟩

