module

public import PeakReview.Proofs.MixedTail

/-! Projection bounds are sampled before the truncation of V and reused unchanged. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def sample (d : ℕ) (z v : Ray) (a b : ZI) : Option (Cell 6) := do
  let N := mScale
  let g := projectionI N a b z N
  let r := projectionI N a b v (3*N/4)
  guard (g.lo ≤ N ∧ r.lo ≤ 3*N/4)
  let vmax := N + roundUp ((N-a.lo)*z.x.hi+(N-b.lo)*z.y.hi) N - g.lo
  let v : Ray := ⟨capI v.x vmax,capI v.y (N+z.x.hi+z.y.hi),v.pos⟩
  guard (rayOK v)
  remains d z v a b g r

def clipped (t p : Duo) (a b : Band) (g : ℕ) : Duo :=
  let vmax := scale +ₙ up ((scale -ₙ a.l) *ₙ t.x.h +ₙ (scale -ₙ b.l) *ₙ t.y.h) scale -ₙ g
  ⟨⟨p.x.l,small p.x.h vmax⟩,⟨p.y.l,small p.y.h (scale +ₙ t.x.h +ₙ t.y.h)⟩⟩

def rMax : ℕ := 750000

structure View where
  m : Data
  v : Duo
  z : Duo

def View.c (o : View) : Six := ⟨o.z,o.v,o.m.a,o.m.b⟩

def View.open (o : View) (d : ℕ) (s u : Bool) :=
  Nat.ble o.m.g.l scale && Nat.ble o.m.r.l rMax && o.v.good &&
    !stop o.m d o.v o.z s u

def view (t p : Duo) (a b : Band) (s u : Bool) : View :=
  let g := proj scale a b t u scale
  let r := proj scale a b p s rMax
  ⟨⟨a,b,g,r⟩,clipped t p a b g.l,t⟩

theorem clipped_val {t p : Duo} {a b : Band} {g : ℕ} (s : Bool) (ha : a.l ≤ scale)
    (hb : b.l ≤ scale) (hg : g ≤ scale) :
    (Ray.mk (capI p.x.val (mScale + roundUp
      ((mScale-a.val.lo)*t.x.val.hi+(mScale-b.val.lo)*t.y.val.hi) mScale - g))
      (capI p.y.val (mScale+t.x.val.hi+t.y.val.hi)) s) = (clipped t p a b g).val s := by
  have ht : g ≤ scale +ₙ up ((scale -ₙ a.l) *ₙ t.x.h +ₙ (scale -ₙ b.l) *ₙ t.y.h) scale :=
    hg.trans (Nat.le_add_right ..)
  simp only [clipped,Duo.val,Band.val,capI,small_nat,Nat.cast_min]
  rw [Nat.sub_eq,Int.natCast_sub ht]
  simp only [scale_eq,Nat.add_eq,Nat.mul_eq,Int.natCast_add,Int.natCast_mul,up_val,
    Nat.sub_eq,Int.natCast_sub ha,Int.natCast_sub hb]

theorem view_open {d : ℕ} (hd : d < 2) {t p : Duo} {a b : Band} {s u : Bool} {y : Cell 6}
    (ht : t.good) (hp : p.good) (ha : a.good) (hb : b.good)
    (ha' : a.h ≤ scale) (hb' : b.h ≤ scale)
    (h : sample d (t.val u) (p.val s) a.val b.val = some y) :
    (view t p a b s u).open d s u ∧ y = (view t p a b s u).c.val := by
  have hal := ((good_iff _).mp ha).trans ha'
  have hbl := ((good_iff _).mp hb).trans hb'
  let g := proj scale a b t u scale
  let r := proj scale a b p s rMax
  have eg : projectionI mScale a.val b.val (t.val u) mScale = g.val := proj_val ha hb ht u
  have er : projectionI mScale a.val b.val (p.val s) (3*mScale/4) = r.val := proj_val ha hb hp s
  dsimp only [sample] at h
  rw [eg,er] at h
  obtain ⟨⟨hg,hr⟩,h⟩ := guard_some.mp h
  have hg' : g.l ≤ scale := Int.ofNat_le.mp hg
  have hr' : r.l ≤ rMax := Int.ofNat_le.mp hr
  have hc := clipped_val (t := t) (p := p) s hal hbl hg'
  simp only [Duo.val] at hc
  change (Ray.mk _ _ s) = (clipped t p a b g.l).val s at hc
  obtain ⟨hm,h⟩ := guard_some.mp h
  dsimp only [Duo.val] at hm h
  rw [show g.val.lo = (g.l:ℤ) from rfl,hc] at h hm
  rw [duo_good] at hm
  obtain ⟨hx,he⟩ := remains_open hd (m := ⟨a,b,g,r⟩) (t := t) (u := u) h
  have hk : g.h ≤ scale := by simp [g,proj]
  have hn := stop_false ⟨ha',hb',hbl,hk⟩ hal hg' hm ht hx
  refine ⟨?_,he⟩
  change (Nat.ble g.l scale && Nat.ble r.l rMax && (clipped t p a b g.l).good &&
    !stop ⟨a,b,g,r⟩ d (clipped t p a b g.l) t s u) = true
  simp only [hn,hm,Bool.and_true,Bool.not_false,Bool.and_eq_true,Nat.ble_eq,hg',hr',and_self]

