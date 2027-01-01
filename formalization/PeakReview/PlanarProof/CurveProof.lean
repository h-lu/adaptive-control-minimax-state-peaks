module

public import PeakReview.PlanarProof.CurveWindow
public import PeakReview.PlanarProof.CurveVertex
public import PeakReview.PlanarProof.CurveCheck

/-! Exact interpretation of the additional leaf flags. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Curve
open FastBox Plane Plane.Coeff

theorem endpoint_ok {b d c I q J t x g : Fr} (h : endpoint b d c I q J t x g = true) :
    check b.val d.val c.val I.val q.val J.val t.val x.val g.val := by
  change decide (d*(c*x*x+b*I*x)+(d*c-I)*(d*q+(1+J-x)*(x+t)) ≤ g*d*(b*d+x)) = true at h
  simpa [check] using of_decide_eq_true h

private theorem same_m (B : Lower) : (Direct.Lower.mk B.ext B.c).m = B.m := by
  cases B
  rfl

private theorem same_M (B : Lower) : (Direct.Lower.mk B.ext B.c).M = B.M := by
  cases B
  rfl

private theorem same_n (B : Lower) : (Direct.Lower.mk B.ext B.c).n = B.n := by
  cases B
  rfl

private theorem same_a (B : Lower) : (Direct.Lower.mk B.ext B.c).a = B.a := by
  cases B
  rfl

private theorem same_u (B : Lower) : (Direct.Lower.mk B.ext B.c).u = B.u := by
  cases B
  rfl

private theorem same_q (B : Lower) : (Direct.Lower.mk B.ext B.c).q = B.q := by
  cases B
  rfl

private theorem same_I (B : Lower) : (Direct.Lower.mk B.ext B.c).I = B.I := by
  cases B
  rfl

private theorem same_L (B : Lower) : (Direct.Lower.mk B.ext B.c).L = B.L := by
  cases B
  rfl

private theorem same_S (B : Lower) : (Direct.Lower.mk B.ext B.c).S = B.S := by
  cases B
  rfl

private theorem same_s (B : Lower) : (Direct.Lower.mk B.ext B.c).s = B.s := by
  cases B
  rfl

private theorem same_J (B : Lower) : (Direct.Lower.mk B.ext B.c).J = B.J := by
  cases B
  rfl

private theorem same_goal (B : Lower) : (Direct.Lower.mk B.ext B.c).goal = B.goal := by
  cases B
  rfl

private theorem same_t (B : Lower) : (Direct.Lower.mk B.ext B.c).t = B.t := by
  cases B
  rfl

private theorem same_H (B : Lower) : (Direct.Lower.mk B.ext B.c).H = B.H := by
  cases B
  rfl

private theorem same_c₀ (B : Lower) : (Direct.Lower.mk B.ext B.c).c₀ = B.c₀ := by
  cases B
  rfl

private theorem same_extra (B : Lower) : (Direct.Lower.mk B.ext B.c).extra = B.extra := by
  cases B
  rfl

private theorem da (x y : Fr) : Direct.plus x y = x+y := rfl
private theorem ds (x y : Fr) : Direct.minus x y = x-y := rfl
private theorem dm (x y : Fr) : Direct.times x y = x*y := rfl
private theorem dd (x y : Fr) : Direct.over x y = x/y := rfl
private theorem dl (x y : Fr) : Direct.lower x y = min x y := rfl
private theorem du (x y : Fr) : Direct.upper x y = max x y := rfl
private theorem dq (x y : Fr) : Direct.leQ x y ↔ x ≤ y := Iff.rfl
private theorem dt (x y : Fr) : Direct.ltQ x y ↔ x < y := Iff.rfl

theorem speed_ok (B : Lower) : (speed ⟨B.ext,B.c⟩).val = rate B.ref := by
  simp [speed,dl,dd,ds,dm,da,same_a,same_u,same_M,same_n,same_L,same_s,rate]

theorem band_ok {a f q J z y g l u : Fr} (h : band a f q J z y g l u = true) :
    ends a.val f.val q.val J.val z.val y.val g.val l.val u.val := by
  simpa [band,dq,da,dm,ds,ends] using h

theorem vertex_ok {a d c q J z s l u g : Fr} (h : vertexTest a d c q J z s l u g = true) :
    peakTest a.val d.val c.val q.val J.val z.val s.val
      (apex a.val d.val J.val z.val l.val u.val) g.val := by
  simpa [vertexTest,dq,du,dl,da,dm,ds,dd,peakTest,apex] using h

theorem sound {B : Lower} {p : Trial} (h : Low.Live B.ref p) {tag : ℕ}
    (ht : selected tag ⟨B.ext,B.c⟩ = true) : False := by
  simp only [selected,Bool.and_eq_true,decide_eq_true_eq,dm,da,ds,dd,
    same_m,same_n,same_a,same_q,same_I,same_S,same_s,same_J,
    same_goal,same_t,same_H,same_c₀,same_extra] at ht
  obtain ⟨hg,hb⟩ := ht
  simp [dt] at hg
  cases h₆ : Nat.beq tag 6
  · rw [h₆,Bool.cond_false] at hb
    cases h₇ : Nat.beq tag 7
    · rw [h₇,Bool.cond_false] at hb
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
      obtain ⟨ht',hb⟩ := hb
      simp [dt] at ht'
      cases h₈ : Nat.beq tag 8
      · rw [h₈,Bool.cond_false] at hb
        exact exclude_previous h hg.1 hg.2 ht' (by simpa [previous] using band_ok hb)
      rw [h₈,Bool.cond_true,Bool.and_eq_true] at hb
      exact exclude_line h hg.1 hg.2 ht'
        (by simpa [affine,speed_ok] using band_ok hb.1)
        (by simpa [affine,speed_ok] using band_ok hb.2)
    rw [h₇,Bool.cond_true] at hb
    exact exclude_peak h hg.1 hg.2 (by simpa [peakOK,speed_ok] using vertex_ok hb)
  rw [h₆,Bool.cond_true] at hb
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨hc,hl⟩,hu⟩ := hb
  simp [dt,dq,speed_ok] at hc
  exact exclude h hg.1 hg.2 hc.1 hc.2
    (by simpa [speed_ok] using endpoint_ok hl) (by simpa [speed_ok] using endpoint_ok hu)

end StatePeaks.Proof.PlanarProof.Curve
