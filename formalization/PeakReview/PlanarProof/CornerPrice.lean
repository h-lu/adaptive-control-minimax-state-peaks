module

public import Statement

/-!
Polynomial bounds for the mixed estimate, in nonnegative powers of the four
distances to the sides of the rectangle. Each expansion is an exact identity.
-/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Corner

def den (b s : ℝ) := 2*b^2*s
def poly (b : ℝ) := 3*b+2*b^2-1
def wt (b s : ℝ) := (1+b)*b^2*s-(1-b)*poly b
def wy (b s : ℝ) := (1+b)*poly b-(3+b)*b^2*s
def wr (s : ℝ) := 3/2-s
def floorA : ℝ := 24/25

variable {b s : ℝ} (hb : 4/5 ≤ b) (hb' : b ≤ 1) (hs : 21/20 ≤ s) (hs' : s ≤ 7/5)

include hb hb' hs hs'

theorem rect_theta :
    0 ≤ wt b s-den b s*wr s := by
  have hb₀ := sub_nonneg.mpr hb
  have hb₁ := sub_nonneg.mpr hb'
  have hs₀ := sub_nonneg.mpr hs
  have hs₁ := sub_nonneg.mpr hs'
  calc
    0 ≤ (3440/49)*(1-b)^3*(7/5-s)^2 +
      (40480/49)*(1-b)^3*(s-21/20)*(7/5-s) +
      (44880/49)*(1-b)^3*(s-21/20)^2 +
      (46560/49)*(b-4/5)*(1-b)^2*(7/5-s)^2 +
      (212960/49)*(b-4/5)*(1-b)^2*(s-21/20)*(7/5-s) +
      (193840/49)*(b-4/5)*(1-b)^2*(s-21/20)^2 +
      (99650/49)*(b-4/5)^2*(1-b)*(7/5-s)^2 +
      (341400/49)*(b-4/5)^2*(1-b)*(s-21/20)*(7/5-s) +
      (273600/49)*(b-4/5)^2*(1-b)*(s-21/20)^2 +
      (8250/7)*(b-4/5)^3*(7/5-s)^2 +
      3500*(b-4/5)^3*(s-21/20)*(7/5-s) +
      (18000/7)*(b-4/5)^3*(s-21/20)^2 := by positivity
    _ = _ := by unfold wt den wr poly; ring

theorem rect_remain :
    0 ≤ den b s-wt b s := by
  have hb₀ := sub_nonneg.mpr hb
  have hb₁ := sub_nonneg.mpr hb'
  have hs₀ := sub_nonneg.mpr hs
  have hs₁ := sub_nonneg.mpr hs'
  calc
    0 ≤ (1676/7)*(1-b)^3*(7/5-s) +
      (1788/7)*(1-b)^3*(s-21/20) +
      (4140/7)*(b-4/5)*(1-b)^2*(7/5-s) +
      (4420/7)*(b-4/5)*(1-b)^2*(s-21/20) +
      (2525/7)*(b-4/5)^2*(1-b)*(7/5-s) +
      (2700/7)*(b-4/5)^2*(1-b)*(s-21/20) := by positivity
    _ = _ := by unfold wt den poly; ring

theorem rect_price :
    0 ≤ wy b s := by
  have hb₀ := sub_nonneg.mpr hb
  have hb₁ := sub_nonneg.mpr hb'
  have hs₀ := sub_nonneg.mpr hs
  have hs₁ := sub_nonneg.mpr hs'
  calc
    0 ≤ (5676/7)*(1-b)^3*(7/5-s) +
      (3548/7)*(1-b)^3*(s-21/20) +
      (20420/7)*(b-4/5)*(1-b)^2*(7/5-s) +
      (12860/7)*(b-4/5)*(1-b)^2*(s-21/20) +
      (24225/7)*(b-4/5)^2*(1-b)*(7/5-s) +
      (15300/7)*(b-4/5)^2*(1-b)*(s-21/20) +
      (9500/7)*(b-4/5)^3*(7/5-s) +
      (6000/7)*(b-4/5)^3*(s-21/20) := by positivity
    _ = _ := by unfold wy poly; ring

theorem rect_g :
    0 ≤ floorA*((wt b s+wy b s)-2*(1-floorA)*(den b s+wy b s)-2*floorA*wr s*den b s)-b*den b s := by
  have hb₀ := sub_nonneg.mpr hb
  have hb₁ := sub_nonneg.mpr hb'
  have hs₀ := sub_nonneg.mpr hs
  have hs₁ := sub_nonneg.mpr hs'
  calc
    0 ≤ (320256/875)*(1-b)^3*(7/5-s)^2 +
      (406528/875)*(1-b)^3*(s-21/20)*(7/5-s) +
      (68864/175)*(1-b)^3*(s-21/20)^2 +
      (11531904/6125)*(b-4/5)*(1-b)^2*(7/5-s)^2 +
      (16792704/6125)*(b-4/5)*(1-b)^2*(s-21/20)*(7/5-s) +
      (11582976/6125)*(b-4/5)*(1-b)^2*(s-21/20)^2 +
      (3552672/1225)*(b-4/5)^2*(1-b)*(7/5-s)^2 +
      (5505312/1225)*(b-4/5)^2*(1-b)*(s-21/20)*(7/5-s) +
      (3420288/1225)*(b-4/5)^2*(1-b)*(s-21/20)^2 +
      (342264/245)*(b-4/5)^3*(7/5-s)^2 +
      (548504/245)*(b-4/5)^3*(s-21/20)*(7/5-s) +
      (319136/245)*(b-4/5)^3*(s-21/20)^2 := by positivity
    _ = _ := by unfold wt wy den wr floorA poly; ring

theorem rect_plus :
    0 ≤ floorA*((wt b s+wy b s)*s+(3*floorA-2+floorA*wr s)*den b s)-2*b*den b s := by
  have hb₀ := sub_nonneg.mpr hb
  have hb₁ := sub_nonneg.mpr hb'
  have hs₀ := sub_nonneg.mpr hs
  have hs₁ := sub_nonneg.mpr hs'
  calc
    0 ≤ (2241024/875)*(1-b)^3*(7/5-s)^2 +
      (634112/125)*(1-b)^3*(s-21/20)*(7/5-s) +
      (1934336/875)*(1-b)^3*(s-21/20)^2 +
      (8184384/875)*(b-4/5)*(1-b)^2*(7/5-s)^2 +
      (2332992/125)*(b-4/5)*(1-b)^2*(s-21/20)*(7/5-s) +
      (7224576/875)*(b-4/5)*(1-b)^2*(s-21/20)^2 +
      (1973232/175)*(b-4/5)^2*(1-b)*(7/5-s)^2 +
      (566016/25)*(b-4/5)^2*(1-b)*(s-21/20)*(7/5-s) +
      (1774848/175)*(b-4/5)^2*(1-b)*(s-21/20)^2 +
      (156864/35)*(b-4/5)^3*(7/5-s)^2 +
      (45232/5)*(b-4/5)^3*(s-21/20)*(7/5-s) +
      (143296/35)*(b-4/5)^3*(s-21/20)^2 := by positivity
    _ = _ := by unfold wt wy den wr floorA poly; ring

theorem rect_minus :
    0 ≤ floorA*(2*wt b s+(3*floorA-2+floorA*wr s)*den b s-(wt b s+wy b s)*s) := by
  have hb₀ := sub_nonneg.mpr hb
  have hb₁ := sub_nonneg.mpr hb'
  have hs₀ := sub_nonneg.mpr hs
  have hs₁ := sub_nonneg.mpr hs'
  calc
    0 ≤ (115968/6125)*(1-b)^3*(7/5-s)^2 +
      (2527488/6125)*(1-b)^3*(s-21/20)*(7/5-s) +
      (2449152/6125)*(1-b)^3*(s-21/20)^2 +
      (2945088/6125)*(b-4/5)*(1-b)^2*(7/5-s)^2 +
      (12547008/6125)*(b-4/5)*(1-b)^2*(s-21/20)*(7/5-s) +
      (9733632/6125)*(b-4/5)*(1-b)^2*(s-21/20)^2 +
      (1459824/1225)*(b-4/5)^2*(1-b)*(7/5-s)^2 +
      (4137984/1225)*(b-4/5)^2*(1-b)*(s-21/20)*(7/5-s) +
      (2708736/1225)*(b-4/5)^2*(1-b)*(s-21/20)^2 +
      (26064/35)*(b-4/5)^3*(7/5-s)^2 +
      (8832/5)*(b-4/5)^3*(s-21/20)*(7/5-s) +
      (36096/35)*(b-4/5)^3*(s-21/20)^2 := by positivity
    _ = _ := by unfold wt wy den wr floorA poly; ring

theorem rect_size :
    0 ≤ floorA*(den b s+(2*den b s-wt b s+wy b s)*s)-9/5*(b^2*den b s-floorA*wt b s+floorA*wy b s*(2*b-1)) := by
  have hb₀ := sub_nonneg.mpr hb
  have hb₁ := sub_nonneg.mpr hb'
  have hs₀ := sub_nonneg.mpr hs
  have hs₁ := sub_nonneg.mpr hs'
  calc
    0 ≤ (17944128/1225)*(1-b)^4*(7/5-s)^2 +
      (51961152/1225)*(1-b)^4*(s-21/20)*(7/5-s) +
      (33264384/1225)*(1-b)^4*(s-21/20)^2 +
      (1976256/35)*(b-4/5)*(1-b)^3*(7/5-s)^2 +
      (6055872/35)*(b-4/5)*(1-b)^3*(s-21/20)*(7/5-s) +
      (3977472/35)*(b-4/5)*(1-b)^3*(s-21/20)^2 +
      (3742848/49)*(b-4/5)^2*(1-b)^2*(7/5-s)^2 +
      (12521664/49)*(b-4/5)^2*(1-b)^2*(s-21/20)*(7/5-s) +
      (8524800/49)*(b-4/5)^2*(1-b)^2*(s-21/20)^2 +
      (2008080/49)*(b-4/5)^3*(1-b)*(7/5-s)^2 +
      (7829760/49)*(b-4/5)^3*(1-b)*(s-21/20)*(7/5-s) +
      (5621760/49)*(b-4/5)^3*(1-b)*(s-21/20)^2 +
      (311400/49)*(b-4/5)^4*(7/5-s)^2 +
      (1702200/49)*(b-4/5)^4*(s-21/20)*(7/5-s) +
      (1332000/49)*(b-4/5)^4*(s-21/20)^2 := by positivity
    _ = _ := by unfold wt wy den floorA poly; ring

end StatePeaks.Proof.PlanarProof.Corner
