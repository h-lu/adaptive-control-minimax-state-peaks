module

public import PeakReview.Proofs.Pyramid

/-! Coverage of closed clipped cells, including boundary points of the cube and of every cut. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Poly

variable {x y z : HVec n} {s : Simplex n} {w p q : Vec n} {i j k : Fin n} {a b : ℝ}

open Module Submodule

variable {P Q V W : List (HVec n)} {S T : Submodule ℝ (Vec n)} {f u v : HVec n} {r t : Vec n}

theorem Preserves.cones {d : ℕ} {p q : Vec (d+1)} {s : DomainCell (d+1)}
    (H : Preserves (Fin.last d) p q s) (hp : 0 ≤ p (Fin.last d)) (hq : 0 < q (Fin.last d)) :
    ∃ t ∈ StatePeaks.cones s, positiveLast t ∧ represents t p := by
  have face : Face (Fin.last d) s.planes s.verts s.verts ⊤ :=
    ⟨H.solid,⟨q,H.witness,hq,H.full⟩,H.solid.nodup,by simp⟩
  obtain ⟨L,hL,hlen,hsub,hh⟩ :=
    face.triangulate H.point hp Submodule.mem_top (d := d) (by simp [Vec])
  let t : Simplex (d+1) := fun i => L[i.val]?.getD 0
  refine ⟨t,List.mem_map.mpr ⟨L,hL,rfl⟩,?_,hh.represented ?_⟩
  · intro j
    apply H.solid.positive _ (hsub ?_)
    have hj : j.val < L.length := by rw [hlen];exact j.isLt
    simp only [t,List.getElem?_eq_getElem hj,Option.getD_some]
    exact List.getElem_mem hj
  intro v hv
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨⟨k,by omega⟩,by simp [t,hk]⟩

theorem cones : Claim.cones := by
  rintro d P ⟨q,hq,hint,hQ⟩ p hp hb hP
  have hi : 0 < q (Fin.last d) := by rw [hq];exact zero_lt_one
  obtain ⟨s,hs,H⟩ := (initial hq hint hp hb).all (P := P) hi.le
    (fun f hf => by rw [at_form];exact hP f hf)
    (fun f hf hn => by rw [at_form];exact hQ f hf hn)
  exact ⟨s,hs,H.cones (by rw [hp];exact zero_le_one) hi⟩

