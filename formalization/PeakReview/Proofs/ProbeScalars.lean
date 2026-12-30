module

public import PeakReview.Proofs.GainFactor

/-! Ordered scalar coordinates of a probe. The first row may be either physical row. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

structure Pair where
  a : ℝ
  b : ℝ
  h : ℝ
  m : ℝ
  e : ℝ
  f : ℝ
  w : ℝ
  y : ℝ
  Z : ℝ
  t : ℝ

def ordered (B : Probe) (i : Fin 2) : Pair :=
  ⟨B.d i,B.d (other i),B.H i i,B.H i (other i),B.H (other i) i,B.H (other i) (other i),
    B.w i,B.w (other i),B.z i,B.z (other i)⟩

namespace Pair

variable {d : Pair} {first : Bool}

def X (d : Pair) := d.h*d.Z + d.m*d.t + d.w
def Y (d : Pair) := d.e*d.Z + d.f*d.t + d.y
def r (d : Pair) := d.a*d.Z + d.b*d.t
def s (d : Pair) := d.a*d.X + d.b*d.Y
def g (d : Pair) := d.a*(d.h*d.X + d.m*d.Y) + d.b*(d.e*d.X + d.f*d.Y)
def L (d : Pair) := (d.h*d.f-d.m*d.e)*d.r + (d.a*d.f-d.b*d.e)*d.w + (d.b*d.h-d.a*d.m)*d.y
def c (d : Pair) := 2-d.b
def cost (d : Pair) (first : Bool) := if first then d.c else 2-d.a
def goal (d : Pair) (first : Bool) (l : ℝ) := |d.g-l*d.s| ≤ 2+d.cost first*|d.s|
def M (d : Pair) := max |d.Z| |d.t|
def U (d : Pair) := d.a+d.b
def E (d : Pair) := 1-d.b
def τ (d : Pair) := d.h+d.f-d.c
def A (d : Pair) := d.a/d.b
def F (d : Pair) := d.f+d.A*d.m
def Bx (d : Pair) := d.b*d.e+d.a*(d.h-d.f)-d.a*d.A*d.m
def P₀ (d : Pair) := d.e-d.A*(d.c-d.h)
def Q₀ (d : Pair) := d.c-d.F

def swap (d : Pair) : Pair := ⟨d.b,d.a,d.f,d.e,d.m,d.h,d.y,d.w,d.t,d.Z⟩
def flip (d : Pair) : Pair := ⟨d.a,d.b,-d.h,-d.m,-d.e,-d.f,-d.w,-d.y,d.Z,d.t⟩
def rev (d : Pair) : Pair := ⟨d.a,d.b,d.h,d.m,d.e,d.f,-d.w,-d.y,-d.Z,-d.t⟩

structure Good (d : Pair) : Prop where
  a : 0 ≤ d.a
  b : 0 ≤ d.b
  h : |d.h| ≤ 1-d.a
  m : |d.m| ≤ d.E
  e : |d.e| ≤ 1
  f : |d.f| ≤ 1
  w : |d.w| ≤ 1-|d.r|
  y : |d.y| ≤ 1

def Legal (d : Pair) (first : Bool) := if first then d.Good else d.swap.Good

theorem ordered_X (B : Probe) (i) : (ordered B i).X = B.x i := by
  rw [Probe.x,Pi.add_apply,mulVec,Plane.dot i];rfl

theorem ordered_Y (B : Probe) (i) : (ordered B i).Y = B.x (other i) := by
  rw [Probe.x,Pi.add_apply,mulVec,Plane.dot i];rfl

theorem ordered_r (B : Probe) (i) : (ordered B i).r = B.d ⬝ᵥ B.z := (Plane.dot i _ _).symm

theorem ordered_s (B : Probe) (i) : (ordered B i).s = B.s := by
  rw [s,ordered_X,ordered_Y,Probe.s,Plane.dot i];rfl

theorem ordered_g (B : Probe) (i) : (ordered B i).g = B.g := by
  rw [g,ordered_X,ordered_Y,Probe.g,Plane.dot i,mulVec,Plane.dot i,mulVec,Plane.dot i];rfl

theorem ordered_good (h : B.data) : (ordered B B.i).Good := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  exact ⟨(h₁ _).1,(h₁ _).1,le_sub_iff_add_le.mpr (h₁ _).2.1,le_sub_iff_add_le.mpr (h₁ _).2.1,
    (h₁ _).2.2,(h₁ _).2.2,by rw [ordered_r];exact le_sub_iff_add_le.mpr h₃,
    (abs_coord _ _).trans h₂⟩

theorem ordered_swap (B : Probe) (j) : (ordered B j).swap = ordered B (other j) := by
  simp [ordered,swap]

theorem ordered_legal (h : B.data) (j) : (ordered B j).Legal (decide (j = B.i)) := by
  rcases Plane.cases j B.i with h₁|h₁
  · rw [h₁];simpa [Legal] using ordered_good h
  rw [Legal,ite_eq_right (by simp [←h₁]),ordered_swap,h₁];exact ordered_good h

theorem ordered_cost (B : Probe) (j) : (ordered B j).cost (decide (j = B.i)) = 2-B.d (other B.i) := by
  rcases Plane.cases j B.i with h|h
  · simp [h,cost,c,ordered]
  simp [←h,cost,ordered]

theorem ordered_goal (B : Probe) (j l) : (ordered B j).goal (decide (j = B.i)) l ↔ B.aim l := by
  rw [goal,ordered_cost,ordered_g,ordered_s];rfl

