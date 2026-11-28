import Mathlib

/-! # Uniform semiconvexity of any finite family of disjoint parabolic bumps -/

namespace Erdos142.DeformedGaps

/-- With disjoint plateau interiors, this function minus x² is the sum of
    their nonnegative parabolic bumps. -/
noncomputable def envelope : List (ℝ × ℝ) → ℝ → ℝ
  | [], x => x^2
  | (a,b) :: intervals, x => max ((a+b)*x-a*b) (envelope intervals x)

theorem envelope_sq_le (intervals : List (ℝ × ℝ)) (x : ℝ) :
    x^2 ≤ envelope intervals x := by
  induction intervals with
  | nil => rfl
  | cons ab t ih =>
    rcases ab with ⟨a,b⟩
    exact ih.trans (le_max_right _ _)

theorem envelope_midpoint (intervals : List (ℝ × ℝ)) (x z : ℝ) :
    2*envelope intervals ((x+z)/2) ≤ envelope intervals x+envelope intervals z := by
  induction intervals with
  | nil => simp only [envelope]; nlinarith [sq_nonneg (x-z)]
  | cons ab t ih =>
    rcases ab with ⟨a,b⟩
    simp only [envelope]
    by_cases h : (a+b)*((x+z)/2)-a*b ≤ envelope t ((x+z)/2)
    · rw [max_eq_right h]
      linarith only [ih,le_max_right ((a+b)*x-a*b) (envelope t x),
        le_max_right ((a+b)*z-a*b) (envelope t z)]
    · rw [max_eq_left (le_of_not_ge h)]
      linarith only [le_max_left ((a+b)*x-a*b) (envelope t x),
        le_max_left ((a+b)*z-a*b) (envelope t z)]

theorem bumps_midpoint (intervals : List (ℝ × ℝ)) (x z : ℝ) :
    envelope intervals ((x+z)/2) - ((x+z)/2)^2 ≤
      ((envelope intervals x - x^2)+(envelope intervals z-z^2))/2 + (x-z)^2/4 := by
  linarith only [envelope_midpoint intervals x z]

theorem clipping_envelope (a b x : ℝ) :
    max ((a+b)*x-a*b) (x^2) - x^2 = max ((x-a)*(b-x)) 0 := by
  have h : (a+b)*x-a*b = (x-a)*(b-x)+x^2 := by ring
  rw [h]
  by_cases hd : 0 ≤ (x-a)*(b-x)
  · rw [max_eq_left (by linarith : x^2 ≤ (x-a)*(b-x)+x^2),max_eq_left hd]
    ring
  · rw [max_eq_right (by linarith : (x-a)*(b-x)+x^2 ≤ x^2),max_eq_right (le_of_not_ge hd)]
    ring

end Erdos142.DeformedGaps

#print axioms Erdos142.DeformedGaps.bumps_midpoint
