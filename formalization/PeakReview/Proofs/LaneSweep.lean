module

public import PeakReview.Proofs.LaneMatch

/-! Proof rule for one level of any size or any consecutive part of a level. A failure path would have to continue into a verified output position. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp BatchOp

variable {i : Fin 32} {c t : Cell 9} {j : ℕ}


structure Retain (i : Fin 32) where
  test : {n : ℕ} → Nine n → Test n
  sound : ∀ {n : ℕ} {s : Nine n} {j}, Depth.Risk i (read9 s j) → (test s).val j

def all (i : Fin 32) : Retain i where
  test := fun _ => Test.fixed _ true
  sound := fun _ => rfl

def finalMatch (e : Test n) (s : Nine n) (m : ℕ) (v : Words) :=
  bif Nat.beq m 0 then e.ok && Nat.beq e.raw 0 else confirms e s m v

theorem finalMatch_ok {e : Test n} {s : Nine n} {m : ℕ} {v : Words} (hj : j<n)
    (hp : e.val j) (hc : finalMatch e s m v) :
    ∃ k, k<m ∧ read9 s j = decode v k := by
  simp only [finalMatch,Bool.cond_eq_ite] at hc
  split at hc
  · obtain ⟨he,ho⟩ := Bool.and_eq_true_iff.mp hc
    rw [(e.valid he).off (Nat.beq_eq.mp ho) hj] at hp
    contradiction
  exact confirmed hj hp hc

def result (r : Retain i) (o : Output n) (m : ℕ) (v : Words) :=
  finalMatch (o.ok ∧ᵥ r.test o.cells) o.cells m v

theorem result_ok (r : Retain i) {o : Output n} {m : ℕ} {v : Words}
    (h : result r o m v) (hs : Misses i m v) : ¬ Travels i o := by
  rintro ⟨j,hj,he,hr⟩
  have hp : (o.ok ∧ᵥ r.test o.cells).val j := Bool.and_eq_true_iff.mpr ⟨he,r.sound hr⟩
  obtain ⟨k,hk,hw⟩ := finalMatch_ok hj hp h
  rw [hw] at hr
  exact hs k hk hr

structure Block where
  count : ℕ
  raw : Words

def Block.empty : Block := ⟨0,fun _ => 0⟩
def Block.ok (i : Fin 32) (u : Block) := Misses i u.count u.raw
def Block.add (u v : Block) := Block.mk (u.count +ₗ v.count) (combine u.count u.raw v.raw)
def Block.part (u : Block) (d m : ℕ) := Block.mk m (skip u.raw d)
def Block.sweep (r : Retain i) (u v : Block) :=
  let p := batch u.count u.raw
  parentOK p && result r (step i (nextInputs p)) v.count v.raw

namespace Block

theorem empty_ok (i) : empty.ok i := Misses.zero i (fun _ => 0)
theorem ok.add {a b : Block} (ha : a.ok i) (hb : b.ok i) : (a.add b).ok i :=
  Misses.append ha hb

theorem ok.part {v : Block} (hv : v.ok i) (d m : ℕ) (he : Nat.ble (d +ₗ m) v.count) :
    (v.part d m).ok i :=
  Misses.slice hv (Nat.ble_eq.mp he)

theorem pass {a b : Block} (r : Retain i) (hi : i.val/8=1 ∨ i.val/8=2)
    (ht : a.sweep r b) (hb : b.ok i) : a.ok i := by
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp ht
  intro j hj hr
  rw [←batch_read _ hj] at hr
  exact result_ok r h₁ hb (child_path hi h₀ hj hr)

def beginAt (r : Retain i) (v : Block) :=
  let s := fun k => Number.fixed 1 ((termRoot i k).lo.toNat)
  let t := fun k => Number.fixed 1 ((termRoot i k).hi.toNat)
  result r (step i (fun k => ⟨s k,t k⟩)) v.count v.raw

theorem origin_cell (i : Fin 32) :
    read9 (n := 1) (fun k => ⟨Number.fixed 1 ((termRoot i k).lo.toNat),
      Number.fixed 1 ((termRoot i k).hi.toNat)⟩) 0 = termRoot i := by
  funext k
  exact (show ∀ i : Fin 32, ∀ k, (ZI.mk (↑((termRoot i k).lo.toNat)) (↑((termRoot i k).hi.toNat))) =
      termRoot i k by decide +kernel) i k

theorem from_root (r : Retain i) (hi : i.val/8=1 ∨ i.val/8=2) {v : Block}
    (ht : beginAt r v) (hv : v.ok i) (ha : Depth.clear i 250) :
    verifyTree (termNode i) 144 (termRoot i) = true := by
  apply Depth.safe_root ha
  intro t he hr
  rw [←origin_cell i] at he
  exact result_ok r ht hv (travel_of_open hi (by decide : 0<1) he hr)

