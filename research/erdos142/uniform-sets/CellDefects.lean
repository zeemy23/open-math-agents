import Mathlib

namespace Erdos142.Uniform

/-- The label of the cell containing an integer lift, before reduction modulo its row count. -/
def cellLabel (P q x : ℤ) : ℤ := (q * x) / P

/-- The rounding error in a second difference has absolute value strictly below two cell widths. -/
theorem cell_defect_scaled {P q a b c z d : ℤ} (hP : 0 < P)
    (h : a + c - 2*b = P*z+d) :
    |P * (cellLabel P q a + cellLabel P q c - 2*cellLabel P q b - q*z) - q*d| < 2*P := by
  let r := fun x : ℤ ↦ (q*x) % P
  have hdiv (x : ℤ) : r x + P * cellLabel P q x = q*x := by
    simpa only [r, cellLabel, mul_comm P _] using Int.emod_add_ediv_mul (q*x) P
  have hr₀ (x : ℤ) : 0 ≤ r x := Int.emod_nonneg _ hP.ne'
  have hr₁ (x : ℤ) : r x < P := Int.emod_lt_of_pos _ hP
  have hid : P * (cellLabel P q a + cellLabel P q c - 2*cellLabel P q b - q*z) - q*d =
      2*r b - r a - r c := by
    linear_combination hdiv a + hdiv c - 2 * hdiv b + q * h
  rw [hid, abs_lt]
  exact ⟨by linarith only [hr₀ b, hr₁ a, hr₁ c], by linarith only [hr₁ b, hr₀ a, hr₀ c]⟩

/-- A modular arithmetic progression induces one of the three possible row carries. -/
theorem cell_defect_exact {P q a b c z : ℤ} (hP : 0 < P)
    (h : a + c - 2*b = P*z) :
    ∃ w : ℤ, cellLabel P q a + cellLabel P q c - 2*cellLabel P q b = q*z+w ∧
      (w = -1 ∨ w = 0 ∨ w = 1) := by
  let w := cellLabel P q a + cellLabel P q c - 2*cellLabel P q b - q*z
  refine ⟨w, by dsimp [w]; ring, ?_⟩
  have hs := cell_defect_scaled (q := q) (d := 0) hP (by simpa using h)
  change |P*w-q*0| < 2*P at hs
  rw [mul_zero, sub_zero, abs_mul, abs_of_pos hP, mul_comm 2] at hs
  have hw : |w| < 2 := lt_of_mul_lt_mul_left hs hP.le
  rw [abs_lt] at hw
  omega

/-- Defects smaller than one coarse cell increase the integral row-carry bound to two. -/
theorem cell_defect_bounded {P q a b c z d : ℤ} (hP : 0 < P)
    (h : a + c - 2*b = P*z+d) (hd : |q*d| < P) :
    ∃ w : ℤ, cellLabel P q a + cellLabel P q c - 2*cellLabel P q b = q*z+w ∧ |w| ≤ 2 := by
  let w := cellLabel P q a + cellLabel P q c - 2*cellLabel P q b - q*z
  refine ⟨w, by dsimp [w]; ring, ?_⟩
  have hs := cell_defect_scaled (q := q) hP h
  change |P*w-q*d| < 2*P at hs
  have h₁ : |P*w| ≤ |P*w-q*d| + |q*d| := by
    simpa using abs_add_le (P*w-q*d) (q*d)
  have h₂ : P*|w| < P*3 := by
    rw [abs_mul, abs_of_pos hP] at h₁
    linarith only [h₁, hs, hd]
  have hw : |w| < 3 := lt_of_mul_lt_mul_left h₂ hP.le
  omega

/-- After the three labels have agreed, a common fibre residue forces an exact
integer second difference if the physical defect is smaller than the stride. -/
theorem cell_defect_zero_of_same_row {P q a b c z d stride : ℤ} (hP : 0 < P)
    (hq : 3 ≤ q) (h : a+c-2*b = P*z+d) (hd : |q*d| < P)
    (ha : cellLabel P q a = cellLabel P q b) (hc : cellLabel P q c = cellLabel P q b)
    (hstride : stride ∣ a+c-2*b) (hsmall : |d| < stride) :
    a+c-2*b = 0 := by
  obtain ⟨w, hw, hbound⟩ := cell_defect_bounded hP h hd
  rw [ha, hc] at hw
  have hw' : q*z = -w := by linarith only [hw]
  have habs : q*|z| ≤ 2 := by
    rw [← abs_of_pos (show 0 < q by omega), ← abs_mul, hw', abs_neg]
    exact hbound
  have hz : z = 0 := by
    by_contra hne
    have hzpos : 0 < |z| := abs_pos.mpr hne
    have haux := mul_le_mul_of_nonneg_left (show 1 ≤ |z| by omega) (show 0 ≤ q by omega)
    linarith only [haux, hq, habs]
  simp only [hz, mul_zero, zero_add] at h
  rw [h] at hstride ⊢
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hstride
  have hn : (d.natAbs : ℤ) < (stride.natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs] using hsmall.trans_le (le_abs_self stride)
  exact_mod_cast hn

/-- Coordinatewise version for all consecutive triples in a tuple of length k. -/
theorem cell_defects_tuple {k : ℕ} {P q D : ℤ} (hP : 0 < P) (hq : 0 ≤ q) (hD : q*D < P)
    (x : ℕ → ℤ)
    (h : ∀ i, i+2 < k → ∃ z d : ℤ, x i+x (i+2)-2*x (i+1) = P*z+d ∧ |d| ≤ D) :
    ∀ i, i+2 < k → ∃ z w : ℤ,
      cellLabel P q (x i)+cellLabel P q (x (i+2))-2*cellLabel P q (x (i+1)) = q*z+w ∧
        |w| ≤ 2 := by
  intro i hi
  obtain ⟨z, d, he, hd⟩ := h i hi
  have hqd : |q*d| < P := by
    rw [abs_mul, abs_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_left hd hq).trans_lt hD
  exact ⟨z, cell_defect_bounded hP he hqd⟩

/-- The four cells in an additive-energy quadruple have row-sum carry at most one. -/
theorem cell_quadruple_carry {P q a b c d z : ℤ} (hP : 0 < P) (h : a+b-c-d = P*z) :
    ∃ w : ℤ, cellLabel P q a + cellLabel P q b - cellLabel P q c - cellLabel P q d =
      q*z+w ∧ (w = -1 ∨ w = 0 ∨ w = 1) := by
  let r := fun x : ℤ ↦ (q*x) % P
  let w := cellLabel P q a + cellLabel P q b - cellLabel P q c - cellLabel P q d - q*z
  refine ⟨w, by dsimp [w]; ring, ?_⟩
  have hdiv (x : ℤ) : r x + P * cellLabel P q x = q*x := by
    simpa only [r, cellLabel, mul_comm P _] using Int.emod_add_ediv_mul (q*x) P
  have hr₀ (x : ℤ) : 0 ≤ r x := Int.emod_nonneg _ hP.ne'
  have hr₁ (x : ℤ) : r x < P := Int.emod_lt_of_pos _ hP
  have he : P*w = r c + r d - r a - r b := by
    dsimp only [w]
    linear_combination hdiv a + hdiv b - hdiv c - hdiv d + q*h
  have hb : |P*w| < 2*P := by
    rw [he, abs_lt]
    exact ⟨by linarith only [hr₀ c, hr₀ d, hr₁ a, hr₁ b],
      by linarith only [hr₁ c, hr₁ d, hr₀ a, hr₀ b]⟩
  rw [abs_mul, abs_of_pos hP, mul_comm 2] at hb
  have hw : |w| < 2 := lt_of_mul_lt_mul_left hb hP.le
  rw [abs_lt] at hw
  omega

#print axioms cell_quadruple_carry
#print axioms cell_defects_tuple
#print axioms cell_defect_zero_of_same_row
#print axioms cell_defect_scaled
#print axioms cell_defect_exact
#print axioms cell_defect_bounded

end Erdos142.Uniform
