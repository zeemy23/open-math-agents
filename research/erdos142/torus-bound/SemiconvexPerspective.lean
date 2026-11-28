import Mathlib

/-! # Perspective and kink estimates for weighted torus shells -/

namespace Erdos142.DeformedGaps

/-- The defect in w at a semiconvex midpoint costs at most d² in 2P. -/
theorem perspective_ordered {x y z A B C d : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hden : A+C ≤ 2*B)
    (hsc : y ≤ (x+z)/2 + d^2/4) :
    x^2/A+z^2/C-2*y^2/B ≥ (x/A-z/C)^2/2 - d^2 := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hC0 : 0 < C := by linarith
  have hAC : 0 < A+C := by linarith
  let m := (x+z)/2
  have hdiff : y^2 ≤ m^2+d^2/2 := by
    change y ≤ m + d^2/4 at hsc
    have h0 : 0 ≤ y+m := by dsimp [m]; linarith
    have h2 : y+m ≤ 2 := by dsimp [m]; linarith
    have h1 := mul_le_mul_of_nonneg_right (show y-m ≤ d^2/4 by linarith) h0
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ d^2/4 by positivity)
    nlinarith
  have hpers : 2*y^2/B ≤ (x+z)^2/(A+C) + d^2 := by
    have hsq : 2*m^2/B ≤ (x+z)^2/(A+C) := by
      apply (div_le_div_iff₀ hB0 hAC).2
      dsimp [m]
      nlinarith [mul_nonneg (sq_nonneg (x+z)) (sub_nonneg.mpr hden)]
    have he := (div_le_div_iff_of_pos_right hB0).2 <|
      (show 2*y^2 ≤ 2*m^2+d^2 by linarith)
    have hd : d^2/B ≤ d^2 := (div_le_iff₀ hB0).2 <|
      (by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hB)])
    rw [add_div] at he
    linarith
  have hid : x^2/A+z^2/C - (x+z)^2/(A+C) =
      A*C/(A+C)*(x/A-z/C)^2 := by field_simp; ring
  have hcoef : 1/2 ≤ A*C/(A+C) := by
    apply (le_div_iff₀ hAC).2
    nlinarith [mul_nonneg hA0.le (sub_nonneg.mpr hC),
      mul_nonneg hC0.le (sub_nonneg.mpr hA)]
  have he := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (x/A-z/C))
  linarith

/-- At unordered midpoints w_y≤c d suffices. -/
theorem perspective_unordered {x y z A B C d c : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hy : 0 ≤ y) (hc : y ≤ c*d) :
    x^2/A+z^2/C-2*y^2/B ≥ (x/A-z/C)^2/2 - 2*c^2*d^2 := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hC0 : 0 < C := by linarith
  have hxpin : (x/A)^2 ≤ x^2/A := by
    have he := mul_nonneg (sq_nonneg (x/A)) (sub_nonneg.mpr hA)
    have hid : (x/A)^2*A = x^2/A := by field_simp
    nlinarith
  have hzpin : (z/C)^2 ≤ z^2/C := by
    have he := mul_nonneg (sq_nonneg (z/C)) (sub_nonneg.mpr hC)
    have hid : (z/C)^2*C = z^2/C := by field_simp
    nlinarith
  have hypin : y^2/B ≤ y^2 := (div_le_iff₀ hB0).2 <|
    (by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hB)])
  have hc2 := mul_self_le_mul_self hy hc
  have hbound : (x/A-z/C)^2/2 ≤ (x/A)^2+(z/C)^2 := by
    nlinarith only [sq_nonneg (x/A+z/C)]
  have hcy : y^2 ≤ c^2*d^2 := by nlinarith only [hc2]
  rw [mul_div_assoc]
  linarith only [hxpin,hzpin,hypin,hbound,hcy]

/-- A convex kink pays for a jump separating two endpoints at distance γ. -/
theorem kink_gain {x z k γ : ℝ} (hx : x ≤ k-γ) (hz : k+γ ≤ z) (hγ : 0 ≤ γ) :
    2*γ ≤ |x-k|+|z-k|-2*|(x+z)/2-k| := by
  rw [abs_of_nonpos (by linarith : x-k ≤ 0),abs_of_nonneg (by linarith : 0 ≤ z-k)]
  by_cases h : 0 ≤ (x+z)/2-k
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos (le_of_not_ge h)]; linarith

end Erdos142.DeformedGaps

#print axioms Erdos142.DeformedGaps.perspective_ordered
#print axioms Erdos142.DeformedGaps.perspective_unordered
#print axioms Erdos142.DeformedGaps.kink_gain
