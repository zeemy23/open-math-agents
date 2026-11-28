import Mathlib

open Finset

namespace Erdos142.Upper

/-- On a set of retained frequencies, a mixed Fourier sum is bounded by the
bare mass at high coefficients plus the threshold times the entire bare mass. -/
theorem mixed_mass {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (t : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1)
    (hc : ∀ i ∈ s, c i ≤ 1) (ht : 0 ≤ t) :
    ∑ i ∈ s, a i * b i * c i ≤
      ∑ i ∈ s.filter (fun i => t ≤ b i), a i + t * ∑ i ∈ s, a i := by
  classical
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hab := mul_nonneg (ha i hi) (hb i hi).1
  have h1 : a i * b i * c i ≤ a i * b i := by
    simpa using mul_le_mul_of_nonneg_left (hc i hi) hab
  by_cases hit : t ≤ b i
  · simp only [if_pos hit]
    have h2 : a i * b i ≤ a i := by
      simpa using mul_le_mul_of_nonneg_left (hb i hi).2 (ha i hi)
    exact h1.trans (h2.trans (le_add_of_nonneg_right (mul_nonneg ht (ha i hi))))
  · simp only [if_neg hit, zero_add]
    exact h1.trans (by simpa [mul_comm] using
      mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hit)) (ha i hi))

/-- The algebraic dichotomy uses the cutoff 1/(8192u), where u will be the
square root of the initial logarithmic density loss. -/
theorem rank_gain_cases {mass bare high target u : ℝ} (hu : 0 < u) (htarget : 0 ≤ target)
    (hlower : (1-1/256 : ℝ)*target ≤ mass)
    (hupper : mass ≤ high + (1/(8192*u))*bare) :
    4*u*target ≤ bare ∨ (1-5/1024 : ℝ)*target ≤ high := by
  by_cases h : 4*u*target ≤ bare
  · exact Or.inl h
  · right
    have ht : 0 < 8192*u := by positivity
    have hsmall : (1/(8192*u))*bare < target/2048 := by
      rw [one_div_mul_eq_div]
      apply (div_lt_iff₀ ht).2
      nlinarith [lt_of_not_ge h]
    linarith

theorem cheap_gain (s : ℝ) (hs : (1+1/128 : ℝ) ≤ s) :
    (1+1/1024 : ℝ) ≤ (1-3/512 : ℝ)*s ∧
      (1-3/512 : ℝ)*s ≤ (1-1/2048 : ℝ)*(1-1/8192 : ℝ)^2*(1-5/1024 : ℝ)*s := by
  constructor <;> nlinarith

/-- Charge the more expensive steps to a gain of order log L each. Multiplying
the final rank by the logarithm of the reciprocal radius costs order L^6. -/
theorem iteration_budget (cheap costly L h K : ℝ)
    (hc : 0 ≤ cheap) (hL : 0 ≤ L) (hlog : h ≤ L)
    (hc_count : cheap ≤ K*L) (he_count : costly*h ≤ K*L) :
    (cheap*L^3 + costly*L^4)*(L*h) ≤ 2*K*L^6 := by
  calc
    (cheap*L^3 + costly*L^4)*(L*h) = (cheap*L^4)*h + (costly*h)*L^5 := by ring
    _ ≤ (cheap*L^4)*L + (costly*h)*L^5 := by gcongr
    _ ≤ ((K*L)*L^4)*L + (K*L)*L^5 := by gcongr
    _ = _ := by ring

end Erdos142.Upper

#print axioms Erdos142.Upper.mixed_mass
#print axioms Erdos142.Upper.rank_gain_cases
#print axioms Erdos142.Upper.cheap_gain
#print axioms Erdos142.Upper.iteration_budget
