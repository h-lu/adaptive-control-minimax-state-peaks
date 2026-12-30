module

public import PeakReview.Proofs.RadiusCost

/-! The two previous observations jointly constrain the earlier transverse width. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

theorem Prefix.cut (h : Prefix T k) (hl : l ≤ k) : Prefix T l := by
  obtain ⟨hp,hu,hw,hz,h₀,hg,hs⟩ := h.trace
  exact ⟨⟨hp,hu,hw,hz,h₀,fun j hj => hg j (by omega),fun j hj => hs j (hj.trans hl)⟩,
    fun j hj => h.safe j (hj.trans hl)⟩

def previous (p : Trial) : Trial := ⟨p.toTape,p.t-1,p.i⟩

theorem Data.two_before (h : Data p) (ht : p.D ≤ D) (ha : a ≤ p.a) :
    ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧
      p.m+p.nMag ≤ 2*D+(1-a)*M+(1-g₀ p)*N ∧
      a*M ≤ D*P D-p.m ∧ g₀ p*N ≤ D*P D-p.nMag := by
  let b := previous p
  have hb : Data b := h.prefix.cut (Nat.sub_le p.t 1)
  have h₁ := hb.before.1
  have h₂ := hb.before.2.2.1
  have ha' : a ≤ b.f := ha.trans (h.af.trans h.past.1)
  have hm : p.m = p.D*b.s := by rw [Trial.m,abs_mul,abs_of_pos h.pos];rfl
  have hn : p.nMag = p.D*b.v := by rw [Trial.nMag,abs_mul,abs_of_pos h.pos];rfl
  have hg : g₀ p = b.G := rfl
  have hc : p.D*P p.D ≤ D*P D := mul_le_mul ht (P_mono h.pos.le ht)
    (P_pos h.pos.le).le (h.pos.le.trans ht)
  have ha₁ := mul_le_mul_of_nonneg_right ha' (m0 b)
  have h₃ : b.s+b.v ≤ 2+2*(1-a)*b.m+2*(1-b.G)*b.nMag := by
    linarith only [ha₁,h₁,h₂,hb.Lsum,hb.Jsum]
  have hl : b.s+2*a*b.m ≤ P p.D := by
    linarith only [ha₁,h₁,hb.Lcap (show b.D ≤ p.D from le_rfl)]
  have hu : b.v+2*b.G*b.nMag ≤ P p.D := by
    linarith only [h₂,hb.Jcap (show b.D ≤ p.D from le_rfl)]
  refine ⟨2*p.D*b.m,2*p.D*b.nMag,mul_nonneg (by linarith [h.pos]) (m0 b),
    mul_nonneg (by linarith [h.pos]) (n0 b),?_,?_,?_⟩
  · rw [hm,hn,hg]
    linarith only [ht,mul_le_mul_of_nonneg_left h₃ h.pos.le]
  · rw [hm];linarith only [hc,mul_le_mul_of_nonneg_left hl h.pos.le]
  · rw [hn,hg];linarith only [hc,mul_le_mul_of_nonneg_left hu h.pos.le]

theorem Data.cut_G (h : Data p) (ht : p.D ≤ D) (ha : a ≤ p.a) (hp : 0 < a)
    (hm : m ≤ p.m) (hn : r ≤ p.nMag) :
    g₀ p*max 0 (m+r-2*D-(1-a)*(D*P D-m)/a) ≤ (1-g₀ p)*(D*P D-r) := by
  obtain ⟨M,N,_,hN,hs,hl,hu⟩ := h.two_before ht ha
  have hg : 0 ≤ g₀ p := (h.prev01 _ _).1
  have hg' := sub_nonneg.mpr h.past1.2.2.1
  have hh : (1-a)*M ≤ (1-a)*(D*P D-m)/a := by
    rw [le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left (hl.trans (sub_le_sub le_rfl hm))
      (sub_nonneg.mpr (ha.trans h.a1))]
  have hx : max 0 (m+r-2*D-(1-a)*(D*P D-m)/a) ≤ (1-g₀ p)*N :=
    max_le (mul_nonneg hg' hN) (by linarith only [hm,hn,hs,hh])
  linarith only [mul_le_mul_of_nonneg_left hx hg,
    mul_le_mul_of_nonneg_left (hu.trans (sub_le_sub le_rfl hn)) hg']

