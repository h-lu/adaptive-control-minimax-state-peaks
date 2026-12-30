module

public import PeakReview.Proofs.ZPass

/-! A common choice of coordinate for both passes and a lower bound on the reverse radius valid all the way down the same path. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Pressure

open Check E7 Depth Mesh.Normal
local notation "N₀" => tScale

variable {i : Fin 32} {c t u y : Cell 9} {P Q R : Ray} {A B X Y Z C D : ZI}
  {a b x w r m lo hi : ℤ} {s f : Bool}


def coord (s : Bool) : Fin 9 := bif s then 0 else 1
def weight (s : Bool) : Fin 9 := bif s then 6 else 7
def arm (s : Bool) (z : Ray) := bif s then z.x else z.y
def item (s : Bool) (t : Cell 9) := (t (coord s)).lo
def rate (s : Bool) (t : Cell 9) := (t (weight s)).lo
def sign (i : Fin 32) := posBit i.val 2
def rad (t : Cell 9) := min N₀ ((N₀+(t 0).lo+(t 1).lo-(t 2).lo)/2)
def Free (i : Fin 32) (s f : Bool) (t : Cell 9) :=
  Loose (sign i) f (item s t) (item (!s) t) (rate s t) (rate (!s) t) (rad t)

theorem arm_init (s : Bool) (i : Fin 32) (c : Cell 9) : arm s (initZ i c) = c (coord s) := by
  cases s <;> rfl

theorem arm_sub (h : raySub P Q) (s : Bool) : sub (arm s P) (arm s Q) := by
  cases s
  · exact h.2.1
  exact h.1

theorem arm_le (P : Ray) (s : Bool) : (arm s P).lo ≤ lower P := by
  cases s
  · exact le_max_right _ _
  exact le_max_left _ _

theorem arm_hi (P : Ray) (s : Bool) : (arm s P).hi ≤ upper P := by
  cases s
  · exact le_max_right _ _
  exact le_max_left _ _

theorem Trace.s1 (h : Trace i c y P Q R A B r) :
    raySub (initZ i c) P := by
  obtain ⟨v,e⟩ := h.start
  exact (subStart e).1

theorem Trace.finish (h : Trace i c y P Q R A B r) (s : Bool) : arm s R = y (coord s) := by
  cases s
  · exact h.y
  exact h.x

theorem Trace.above (h : Trace i c y P Q R A B r) (ht : subcell y t) : rad t ≤ r := by
  rcases h.radius with hr | hr
  · exact (min_le_left ..).trans_eq hr.symm
  have h₀ := h.second.cuts.within.1.2
  have h₁ := h.second.cuts.within.2.1.2
  rw [h.x] at h₀
  rw [h.y] at h₁
  have := ht 0
  have := ht 1
  have := ht 2
  unfold rad;omega

structure View (t : Cell 9) (P : Ray) (A B : ZI) : Prop where
  x : Valid (t 0).lo P.x
  y : Valid (t 1).lo P.y
  a : Valid (t 6).lo A
  b : Valid (t 7).lo B
  hi₁ : (t 6).lo ≤ N₀
  hi₂ : (t 7).lo ≤ N₀

theorem View.keeps (h : View t P A B) (hu : Update P Q A B r)
    (hb : Bound (t 0).lo Q.x) (hs : P.pos = sign i)
    (hm : rad t ≤ r) (he : Free i s f t) :
    Keeps f (item s t) (arm s P) (arm s Q) := by
  unfold Free at he
  rw [←hs] at he
  cases s
  · change Keeps f (t 1).lo P.y Q.y
    rw [hu.y]
    have hx : Valid (t 0).lo Q.x := ⟨h.x.1.trans hu.within.1.1,hb⟩
    exact narrow_keeps h.y hx h.b h.a h.hi₂ hm he
  change Keeps f (t 0).lo P.x Q.x
  rw [hu.x]
  exact narrow_keeps h.x h.y h.a h.b h.hi₁ hm he

theorem Trace.margins (h : Trace i c y P Q R A B r) (hi : middle i)
    (hc : subcell (termRoot i) c) (hu : subcell c y) (ht : subcell y t)
    (he : Free i s f t) : Keeps f (item s t) (arm s P) (y (coord s)) := by
  have hv := sub_trans hu ht
  have hw := sub_trans hc hv
  obtain ⟨hp,_,_,_,_,_,_,ha,hb,_⟩ := root_limits i hi
  have hi₁ := (hw 6).2.1.trans ((hw 6).2.2.trans_eq ha)
  have hi₂ := (hw 7).2.1.trans ((hw 7).2.2.trans_eq hb)
  have ge (k) := (hp k).trans (hc k).1
  have bound (k) : Bound (t k).lo (y k) :=
    ⟨(ht k).1,(ht k).2.1.trans (ht k).2.2⟩
  have hx : Bound (t 0).lo R.x := h.x ▸ bound 0
  have hy : Bound (t 1).lo R.y := h.y ▸ bound 1
  have qx := hx.up h.second.cuts.within.1
  have qy := hy.up h.second.cuts.within.2.1
  have px := qx.up h.first.within.1
  have py := qy.up h.first.within.2.1
  have a0 := (bound 6).up h.second.a
  have b0 := (bound 7).up h.second.b
  have e : View t P (c 6) (c 7) :=
    ⟨⟨(ge 0).trans h.s1.1.1,px⟩,⟨(ge 1).trans h.s1.2.1.1,py⟩,
     ⟨ge 6,a0.up h.a⟩,⟨ge 7,b0.up h.b⟩,hi₁,hi₂⟩
  have g : View t Q A B :=
    ⟨⟨e.x.1.trans h.first.within.1.1,qx⟩,⟨e.y.1.trans h.first.within.2.1.1,qy⟩,
     ⟨(ge 6).trans h.a.1,a0⟩,⟨(ge 7).trans h.b.1,b0⟩,hi₁,hi₂⟩
  have hs : P.pos = sign i := h.s1.2.2
  rw [←h.finish s]
  exact (e.keeps h.first qx hs (min_le_left ..) he).trans
    (g.keeps h.second.cuts hx (h.first.sign.trans hs) (h.above ht) he)

