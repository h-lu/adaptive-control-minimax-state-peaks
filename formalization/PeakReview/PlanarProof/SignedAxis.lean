module

public import PeakReview.PlanarProof.ObservationRows
public import PeakReview.PlanarProof.CornerReal

/-! Signed axis constraints, including directions with a vanishing component.
The physical center is C. The signs of the two vectors determine the two
effective centers when multiplying by the absolute coordinate of the slab. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Observation
open Plane Mesh
variable {L z : Point} {c d u v e A B X M : ℝ}

def polarity (s : Bool) (x : ℝ) := bif s then x else -x

def Aligned (c d u v : ℝ) : Prop :=
  (u = |u| ∧ c*v = d* |v|) ∨ (-u = |u| ∧ -(c*v) = d* |v|)

theorem Aligned.neg (h : Aligned c d u v) : Aligned (-c) (-d) u v := by
  rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
  · left;exact ⟨hu,by linarith⟩
  right;exact ⟨hu,by linarith⟩

theorem Aligned.identity (h : Aligned c d u v) (x : ℝ) :
    |x*u-c*v| = abs (x* |u| -d* |v|) := by
  rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
  · rw [← hu,← hv]
  rw [← hu,← hv]
  apply abs_eq_abs.mpr
  right;ring

theorem Aligned.nonzero (h : Aligned c d u v) (hu : u ≠ 0) :
    c*v*sign u = d* |v| := by
  rcases h with ⟨h,g⟩|⟨h,g⟩
  · have ht := (abs_pos.mpr hu).trans_eq h.symm
    simp [sign,ht.le,g]
  have ht := (abs_pos.mpr hu).trans_eq h.symm
  have h' : ¬ 0 ≤ u := by linarith
  simp [sign,h',g]

theorem aligned {s t : Bool} (hz : onRay s z) (hv : onRay t L) (hc : |c| = |L 0|) :
    ∃ sg : Bool, Aligned c (polarity sg |L 0|) (z 0) (L 0) ∧
      Aligned c (polarity (sg == (t == s)) |L 0|) (z 1) (L 1) := by
  have aux {p : Point} {r : Bool} (hp : onRay r p) :
      ∃ b : Bool, p 0 = polarity b |p 0| ∧ p 1 = polarity (b == r) |p 1| := by
    rcases RealRay.motion hp with h|h
    · refine ⟨true,?_⟩
      have h₀ := congrFun h 0
      have h₁ := congrFun h 1
      cases r <;> simp [RealRay.front,polarity] at h₀ h₁ ⊢ <;> exact ⟨h₀,h₁⟩
    refine ⟨false,?_⟩
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    cases r <;> simp [RealRay.front,polarity] at h₀ h₁ ⊢ <;> exact ⟨h₀,h₁⟩
  have piece {a b k : Bool} {u v x y h : ℝ}
      (hx : u = polarity a x) (hy : v = polarity b y) (hw : c = polarity k h)
      (hu : |u| = x) (hv : |v| = y) :
      Aligned c (polarity (k == (a == b)) h) u v := by
    unfold Aligned
    rw [hu,hv,hx,hy,hw]
    cases a <;> cases b <;> cases k <;> simp [polarity]
  obtain ⟨a,ha,hb⟩ := aux hz
  obtain ⟨b,hl,hr⟩ := aux hv
  obtain ⟨k,hk⟩ : ∃ k : Bool, c = polarity k |L 0| := by
    rcases (abs_eq (abs_nonneg _)).mp hc with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  refine ⟨k == (a == b),piece ha hl hk rfl rfl,?_⟩
  rw [show ((k == (a == b)) == (t == s)) = (k == ((a == s) == (b == t))) by
    cases a <;> cases b <;> cases k <;> cases s <;> cases t <;> decide]
  exact piece hb hr hk rfl rfl

theorem axis_cases (j : Fin 2) (h : Aligned c d (z j) (L j)) :
    axisSupport L z c e B M j = M ∨
      (z j ≠ 0 ∧ axisSupport L z c e B M j * |z j| = B* |cross L z|+(e+d)* |L j|) := by
  unfold axisSupport
  split
  · exact Or.inl rfl
  next hn =>
    rcases min_choice M ((c*L j*sign (z j)+e* |L j|+B* |cross L z|)/ |z j|) with h₁|h₁
    · exact .inl h₁
    right;refine ⟨hn,?_⟩
    rw [h₁,div_mul_cancel₀ _ (abs_ne_zero.mpr hn),h.nonzero hn]
    ring

structure Quote (x y D f A B r s : ℝ) : Prop where
  top : f ≤ A*x+B*(1-x)
  left : f*y ≤ B*D + r*x
  right : f*(1-y) ≤ A*D + s*(1-x)
  face : f = A*x+B*(1-x) ∨ (0 < y ∧ f*y = B*D+r*x) ∨
    (0 < 1-y ∧ f*(1-y) = A*D+s*(1-x))

end StatePeaks.Proof.PlanarProof.Observation
