module

public import PeakReview.Proofs.MiddleStart

/-! Sizes of the inputs before clipping. All normalizing denominators are bounded away from zero. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


namespace Frame

variable (h : Frame i c t u)
include h

theorem lo (j : Fin 9) : 0 ≤ (c j).lo := ((root_limits i h.mid).1 j).trans (h.initial j).1

theorem hi (j : Fin 9) : 0 ≤ (c j).hi := (h.lo j).trans (h.initial j).2.1

theorem qrange : N₀/2 ≤ u.S.q.lo ∧ u.S.q.lo ≤ u.S.q.hi ∧ u.S.q.hi ≤ 3*N₀/4 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hl,hu⟩ := root_limits i h.mid
  have he := sub_trans h.initial h.within 8
  rw [hl,hu] at he
  exact he

theorem ab_max : u.S.w.a.hi ≤ N₀ ∧ u.S.w.b.hi ≤ N₀ := by
  obtain ⟨_,_,_,_,_,_,_,ha,hb,_⟩ := root_limits i h.mid
  exact ⟨(h.sa.2.trans (h.initial 6).2.2).trans_eq ha,
    (h.sb.2.trans (h.initial 7).2.2).trans_eq hb⟩

theorem Xmin : u.S.q.lo ≤ max (c 4).hi (c 5).hi := norm_req h.sx

theorem one (hd : i.val/8 = 1) :
    N₀ ≤ max (c 0).hi (c 1).hi ∧ upper u.S.w.z ≤ roundUp (N₀*N₀) u.S.q.lo ∧
    2*N₀ ≤ (c 2).hi+(c 3).hi ∧ u.S.q.lo ≤ 2*(max (c 2).hi (c 3).hi-N₀) := by
  obtain ⟨p,q,hs,hz,_⟩ := h.start
  rw [hd] at hs
  obtain ⟨hl,hu,hv,hq⟩ := one_req hs
  exact ⟨hl,(upper_mono hz).trans hu,hv,hq⟩

theorem two (hd : i.val/8 = 2) :
    0 < max (c 0).hi (c 1).hi ∧ N₀*N₀ / max (c 0).hi (c 1).hi ≤ u.S.q.lo ∧
    upper u.S.w.z ≤ roundUp (3*N₀*N₀) (2*N₀-u.S.q.hi) ∧
    N₀ ≤ max (c 2).hi (c 3).hi := by
  obtain ⟨p,q,hs,hz,_⟩ := h.start
  rw [hd] at hs
  obtain ⟨hp,hl,hu,hv⟩ := two_req hs
  exact ⟨hp,hl,(upper_mono hz).trans hu,hv⟩

theorem Zmin : N₀ ≤ max (c 0).hi (c 1).hi := by
  rcases h.mid with hd|hd
  · exact (h.one hd).1
  obtain ⟨hp,hl,_⟩ := h.two hd
  have hq : u.S.q.lo < N₀ := by have := h.qrange;unfold tScale at *;omega
  by_contra! ht
  have hh := (Int.ediv_lt_iff_lt_mul hp).mp (hl.trans_lt hq)
  exact hh.not_ge (mul_le_mul_of_nonneg_left ht.le (by decide))

theorem Vmin : N₀ ≤ max (c 2).hi (c 3).hi := by
  rcases h.mid with hd|hd
  · have := (h.one hd).2.2.1;omega
  exact (h.two hd).2.2.2

theorem totals :
    N₀ ≤ (c 0).hi+(c 1).hi ∧ (c 0).hi+(c 1).hi ≤ 5033166 ∧
    N₀ ≤ (c 2).hi+(c 3).hi ∧ (c 2).hi+(c 3).hi ≤ 12163484 ∧
    N₀/2 ≤ (c 4).hi+(c 5).hi ∧ (c 4).hi+(c 5).hi ≤ 25899832 := by
  obtain ⟨_,h₀,h₁,h₂,h₃,h₄,h₅,_⟩ := root_limits i h.mid
  have hx := h.qrange.1.trans h.Xmin
  have hz := h.Zmin
  have hv := h.Vmin
  have h₀' := (h.initial 0).2.2.trans h₀
  have h₁' := (h.initial 1).2.2.trans h₁
  have h₂' := (h.initial 2).2.2.trans h₂
  have h₃' := (h.initial 3).2.2.trans h₃
  have h₄' := (h.initial 4).2.2.trans h₄
  have h₅' := (h.initial 5).2.2.trans h₅
  have := h.hi 0; have := h.hi 1; have := h.hi 2
  have := h.hi 3; have := h.hi 4; have := h.hi 5
  omega

