import Mathlib

/-! # Upward and ordinary mixed-carry inequalities for the deformed torus fibres -/

namespace Erdos142.DeformedGaps

noncomputable def right (b R s : ℝ) : ℝ := b*(1-R)*s
noncomputable def left (b R s : ℝ) : ℝ := 1/2-b*R+b*R*s

/-- An open interval of possible endpoint sums avoids every integer
    translate of every point in the complementary open arc. -/
theorem no_lift {l r s h : ℝ} (hlo : -2*l < s) (hhi : s < 2*r)
    (ht : 2*r < h ∧ h < 1-2*l) (z : ℤ) : s ≠ h + z := by
  intro he
  have hneg : (z : ℝ) < 0 := by linarith
  have hgt : (-1 : ℝ) < z := by linarith
  have hneg' : z < 0 := by exact_mod_cast hneg
  have hgt' : (-1 : ℤ) < z := by exact_mod_cast hgt
  omega

theorem lower_lower {b R x z a c : ℝ}
    (hax : -left b R x < a ∧ a < right b R x)
    (hcz : -left b R z < c ∧ c < right b R z) :
    -2*left b R ((x+z)/2) < a+c ∧ a+c < 2*right b R ((x+z)/2) := by
  unfold left right at *
  constructor <;> linarith

/-- Mixed endpoints: cap is the upper positive arc's subtraction,
    and g is the lower negative arc's addition. -/
theorem lower_upper {b R x z a c cap g : ℝ}
    (hax : -left b R x < a ∧ a < right b R x)
    (hcz : right b R z-1/2+g < c ∧ c < 1/2-left b R z-cap)
    (hcap : b*((3*R-1)/2-z) ≤ cap)
    (hg : b*(R/2-z) ≤ g) :
    let y := (1:ℝ)/4+(x+z)/2;
    -2*left b R y < a+c ∧ a+c < 2*right b R y := by
  dsimp
  unfold left right at *
  constructor <;> linarith

theorem positive_lift {l r v t : ℝ} (hv : 0 ≤ v)
    (ht : r < t ∧ t < 1/2-l-v) : 2*r < 2*t ∧ 2*t < 1-2*l := by
  constructor <;> linarith

theorem negative_lift {l r g v t : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v)
    (ht : r-1/2+g < t ∧ t < -l-v) :
    2*r < 2*t+1 ∧ 2*t+1 < 1-2*l := by
  constructor <;> linarith

/-- The mixed-sign ordinary primary midpoint must preserve angular
    order when the alignment correction vanishes. -/
theorem no_positive_jump {b R u up um ex ez ey gy gm vy : ℝ}
    (hy : 2*u = up+um)
    (hpos : 2*right b R up-1/2 < ex)
    (hneg : 2*right b R um-1/2+2*gm < ez)
    (hmid : ey < 1/2-2*left b R u-2*vy)
    (hsafe : 2*b*(R-u)-2*vy-gy ≤ 1/2)
    (hflat : gy ≤ gm) : ey < (ex+ez)/2+1/2 := by
  unfold left right at *
  have hr := congrArg (fun z : ℝ => b*(1-R)*z) hy
  linarith

/-- The two compensating deformations preserve the aligned exclusion margin. -/
theorem preserve_budget (b R u v g delta : ℝ) :
    2*b*(R-u)-2*(v-delta/2)-(g+delta) = 2*b*(R-u)-2*v-g := by ring

end Erdos142.DeformedGaps

#print axioms Erdos142.DeformedGaps.no_lift
#print axioms Erdos142.DeformedGaps.lower_lower
#print axioms Erdos142.DeformedGaps.lower_upper
#print axioms Erdos142.DeformedGaps.positive_lift
#print axioms Erdos142.DeformedGaps.negative_lift
#print axioms Erdos142.DeformedGaps.no_positive_jump
#print axioms Erdos142.DeformedGaps.preserve_budget
