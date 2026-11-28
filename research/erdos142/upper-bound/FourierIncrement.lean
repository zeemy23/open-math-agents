import Mathlib

/-!
# The Fourier density increment for three-term progressions

The main theorem is `Erdos142.Fourier.increment_of_almost_periods`. It takes
two energy caps, an almost-period estimate for a high-level set, and two
sets that approximately annihilate the indicated frequencies. It produces
a translate of one of the two sets, with an explicit lower bound on density.
The group algebra uses counting probability masses and positive characters.

The existence, quantitative ranks and radii of the Bohr sets in the
accompanying manuscript come from the cited sifting, almost-periodicity
and local Chang theorems. These are inputs to the density increment here.
-/

open Finset
open scoped ComplexConjugate

noncomputable section

namespace Erdos142.Fourier

/-! ## Finite Fourier transform and orthogonality -/

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Fourier transform with counting measure and a positive character.
For a probability mass function this is its characteristic function. -/
def coeff (f : G → ℝ) (χ : AddChar G ℂ) : ℂ := ∑ x, (f x : ℂ) * χ x

end

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem conjugate_pair (χ : AddChar G ℂ) (x y : G) :
    χ x * conj (χ y) = χ (x-y) := by
  rw [sub_eq_add_neg, χ.map_add_eq_mul, ← χ.inv_apply_eq_conj, χ.map_neg_eq_inv]

private theorem squared_coeff (f : G → ℝ) (χ : AddChar G ℂ) :
    ((‖coeff f χ‖^2 : ℝ) : ℂ) =
      ∑ x, ∑ y, ((f x : ℂ) * (f y : ℂ)) * χ (x-y) := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  unfold coeff
  simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [← conjugate_pair]
  ring

/-- Plancherel's identity for a real function on a finite abelian group, with
counting measure on the group and its complex character group. -/
theorem parseval (f : G → ℝ) :
    (∑ χ : AddChar G ℂ, ‖coeff f χ‖^2) =
      (Fintype.card G : ℝ) * ∑ x, (f x)^2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [squared_coeff]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (AddChar G ℂ))) (t := (Finset.univ : Finset G))]
  simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  simp [mul_ite, sub_eq_zero, Finset.mul_sum, pow_two, mul_comm, mul_assoc]

/-- Inversion at the identity, in the same counting normalization. -/
theorem inversion_zero (f : G → ℝ) :
    ∑ χ : AddChar G ℂ, coeff f χ = (Fintype.card G : ℂ) * (f 0 : ℂ) := by
  classical
  unfold coeff
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  simp [mul_ite, mul_comm]

end

/-! ## Convolution and approximate annihilation -/

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Convolution of two real functions with counting measure. -/
def conv (f g : G → ℝ) (x : G) : ℝ := ∑ y, f y * g (x - y)

theorem sum_conv (f g : G → ℝ) :
    ∑ x, conv f g x = (∑ x, f x) * ∑ x, g x := by
  classical
  unfold conv
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum]
  exact congrArg (fun z : ℝ => f y * z) ((Equiv.subRight y).sum_comp g)

theorem conv_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ conv f g x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (hg (x-y))

theorem coeff_conv (f g : G → ℝ) (χ : AddChar G ℂ) :
    coeff (conv f g) χ = coeff f χ * coeff g χ := by
  classical
  unfold coeff conv
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight y)
  intro x
  change (f y : ℂ) * (g (x - y) : ℂ) * χ x =
    ((f y : ℂ) * χ y) * ((g (x - y) : ℂ) * χ (x - y))
  have hχ : χ x = χ (x - y) * χ y := by
    rw [← χ.map_add_eq_mul, sub_add_cancel]
  rw [hχ]
  ring

/-- Approximate annihilation on the support of a probability mass function
gives a lower bound on the modulus of its Fourier coefficient. -/
theorem one_sub_le_norm_coeff {g : G → ℝ} (χ : AddChar G ℂ) {ν : ℝ}
    (hg : ∀ x, 0 ≤ g x) (hsum : ∑ x, g x = 1)
    (hann : ∀ x, g x ≠ 0 → ‖χ x - 1‖ ≤ ν) : 1 - ν ≤ ‖coeff g χ‖ := by
  classical
  have hmass : ∑ x, (g x : ℂ) = 1 := by exact_mod_cast hsum
  have hid : coeff g χ - 1 = ∑ x, (g x : ℂ) * (χ x - 1) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hmass, coeff]
  have hdist : ‖coeff g χ - 1‖ ≤ ν := calc
    ‖coeff g χ - 1‖ = ‖∑ x, (g x : ℂ) * (χ x - 1)‖ := by rw [hid]
    _ ≤ ∑ x, ‖(g x : ℂ) * (χ x - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ x, g x * ν := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hzero : g x = 0
      · simp [hzero]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg x)]
        exact mul_le_mul_of_nonneg_left (hann x hzero) (hg x)
    _ = ν := by rw [← Finset.sum_mul, hsum, one_mul]
  have hrev := norm_sub_norm_le (1 : ℂ) (coeff g χ)
  rw [norm_one, norm_sub_rev] at hrev
  linarith

end

/-! ## Fourier mass and the density on a translate -/

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Uniform counting probability mass on a nonempty finite set. -/
def setPMF (A : Finset G) (x : G) : ℝ :=
  (if x ∈ A then 1 else 0) / A.card

omit [AddCommGroup G] [Fintype G] in
theorem setPMF_nonneg (A : Finset G) (x : G) : 0 ≤ setPMF A x := by
  unfold setPMF
  positivity

omit [AddCommGroup G] in
theorem sum_setPMF (A : Finset G) (hA : A.Nonempty) : ∑ x, setPMF A x = 1 := by
  simp [setPMF, ← Finset.sum_div, Finset.card_ne_zero.mpr hA]

/-- A nonnegative mass of total mass one has a value at least its squared mass. -/
theorem exists_ge_sum_sq {ι : Type*} [Nonempty ι] [Fintype ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1) :
    ∃ z, ∑ i, f i ^ 2 ≤ f z := by
  classical
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨z, ?_⟩
  calc
    ∑ i, f i ^ 2 ≤ ∑ i, f i * f z := by
      apply Finset.sum_le_sum
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hz i hi) (hf i)
    _ = f z := by rw [← Finset.sum_mul, hs, one_mul]

/-- Counts representations of a point in a sum of the two uniform measures. -/
theorem setPMF_pair_count (A T : Finset G) (z : G) :
    (∑ y, setPMF T y * setPMF A (z+y)) =
      ((T.filter (fun y => z+y ∈ A)).card : ℝ) / (T.card * A.card) := by
  classical
  calc
    _ = ∑ y, (if y ∈ T ∧ z+y ∈ A then (1 : ℝ) else 0) / (T.card * A.card) := by
      apply Finset.sum_congr rfl
      intro y hy
      by_cases ht : y ∈ T <;> by_cases ha : z+y ∈ A <;>
        simp [setPMF, ht, ha, mul_comm]
    _ = _ := by
      rw [← Finset.sum_div]
      congr 1
      have hid : Finset.univ.filter (fun y => y ∈ T ∧ z+y ∈ A) =
          T.filter (fun y => z+y ∈ A) := by ext x; simp
      simp only [Finset.sum_boole, hid]

omit [DecidableEq G] in
/-- Negating the argument preserves the distance of a finite character from one. -/
theorem norm_neg_char_sub_one (χ : AddChar G ℂ) (x : G) :
    ‖χ (-x) - 1‖ = ‖χ x - 1‖ := by
  calc
    _ = ‖χ x‖ * ‖χ (-x) - 1‖ := by rw [χ.norm_apply, one_mul]
    _ = ‖χ x * (χ (-x) - 1)‖ := (norm_mul _ _).symm
    _ = ‖1 - χ x‖ := by rw [mul_sub, ← χ.map_add_eq_mul]; simp
    _ = _ := norm_sub_rev _ _

/-- A finite group has a translate of T on which the density of A rises by
the indicated factor whenever T nearly annihilates the selected characters. -/
theorem exists_translate_density (A T : Finset G) (hA : A.Nonempty) (hT : T.Nonempty)
    (U : Finset (AddChar G ℂ)) {ν : ℝ} (hν : ν ≤ 1)
    (hann : ∀ χ ∈ U, ∀ x ∈ T, ‖χ x - 1‖ ≤ ν) :
    ∃ z : G, (A.card : ℝ) / Fintype.card G * (1-ν)^2 *
      (∑ χ ∈ U, ‖coeff (setPMF A) χ‖^2) ≤
      ((T.filter (fun x => z+x ∈ A)).card : ℝ) / T.card := by
  classical
  let t : G → ℝ := fun y => setPMF T (-y)
  let a := setPMF A
  have ht0 (y : G) : 0 ≤ t y := setPMF_nonneg T (-y)
  have ht1 : ∑ y, t y = 1 :=
    (Equiv.sum_comp (Equiv.neg G) (setPMF T)).trans (sum_setPMF T hT)
  have ha0 (y : G) : 0 ≤ a y := setPMF_nonneg A y
  have ha1 : ∑ y, a y = 1 := sum_setPMF A hA
  have hc (χ : AddChar G ℂ) (hχ : χ ∈ U) : 1-ν ≤ ‖coeff t χ‖ := by
    apply one_sub_le_norm_coeff χ ht0 ht1
    intro y hy
    have hmem : -y ∈ T := by
      by_contra h
      exact hy (by simp [t, setPMF, h])
    rw [← norm_neg_char_sub_one χ y]
    exact hann χ hχ (-y) hmem
  have he : (1-ν)^2 * (∑ χ ∈ U, ‖coeff a χ‖^2) ≤
      (Fintype.card G : ℝ) * ∑ z, conv t a z ^ 2 := by
    rw [← parseval, Finset.mul_sum]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      (fun i _ _ => sq_nonneg ‖coeff (conv t a) i‖))
    apply Finset.sum_le_sum
    intro χ hχ
    rw [coeff_conv, norm_mul, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (sub_nonneg.mpr hν) (hc χ hχ) 2
  have hsum : ∑ z, conv t a z = 1 := by rw [sum_conv, ht1, ha1, one_mul]
  obtain ⟨z, hz⟩ := exists_ge_sum_sq (conv t a) (conv_nonneg ht0 ha0) hsum
  have hpair : conv t a z = ((T.filter (fun y => z+y ∈ A)).card : ℝ) /
      (T.card * A.card) := by
    calc
      _ = ∑ y, setPMF T y * setPMF A (z+y) := by
        unfold conv
        apply Fintype.sum_equiv (Equiv.neg G)
        intro y
        simp [t, a, sub_eq_add_neg]
      _ = _ := setPMF_pair_count A T z
  have htpos : (T.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hT
  have hapos : (A.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hA
  have hnpos : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨z, ?_⟩
  calc
    _ = ((A.card : ℝ) / Fintype.card G) * ((1-ν)^2 * ∑ χ ∈ U, ‖coeff a χ‖^2) := by
      dsimp [a]
      ring
    _ ≤ ((A.card : ℝ) / Fintype.card G) * ((Fintype.card G : ℝ) * conv t a z) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact he.trans (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = _ := by rw [hpair]; field_simp

end

/-! ## Fourier mass captured by the symmetric smoother -/

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

def reflect (f : G → ℝ) (x : G) : ℝ := f (-x)

/-- Difference convolution in the orientation f(y)g(x+y). -/
def corr (f g : G → ℝ) : G → ℝ := conv (reflect f) g

/-- Apply convolution by x exactly k times, with the initial function f. -/
def smooth (k : ℕ) (x f : G → ℝ) : G → ℝ :=
  match k with
  | 0 => f
  | n + 1 => conv x (smooth n x f)

/-- Autocorrelation of a, convolved with the law of b minus c. -/
def mixedKernel (a b c : G → ℝ) : G → ℝ := conv (corr a a) (corr c b)

def mixedWeight (a b c : G → ℝ) (χ : AddChar G ℂ) : ℝ :=
  ‖coeff a χ‖ ^ 2 * ‖coeff b χ‖ * ‖coeff c χ‖

def halfSpectrum (x : G → ℝ) : Finset (AddChar G ℂ) := by
  classical
  exact Finset.univ.filter (fun χ => (1/2 : ℝ) ≤ ‖coeff x χ‖)

theorem coeff_reflect (f : G → ℝ) (χ : AddChar G ℂ) :
    coeff (reflect f) χ = conj (coeff f χ) := by
  classical
  simp only [coeff, reflect, map_sum, map_mul, Complex.conj_ofReal]
  apply Fintype.sum_equiv (Equiv.neg G)
  intro x
  change (f (-x) : ℂ) * χ x = (f (-x) : ℂ) * conj (χ (-x))
  rw [← χ.inv_apply_eq_conj, χ.map_neg_eq_inv, inv_inv]

theorem coeff_smooth (n : ℕ) (x f : G → ℝ) (χ : AddChar G ℂ) :
    coeff (smooth n x f) χ = coeff x χ ^ n * coeff f χ := by
  induction n with
  | zero => simp [smooth]
  | succ n ih => rw [smooth, coeff_conv, ih, pow_succ]; ring

theorem norm_coeff_mixedKernel (a b c : G → ℝ) (χ : AddChar G ℂ) :
    ‖coeff (mixedKernel a b c) χ‖ = mixedWeight a b c χ := by
  simp only [mixedKernel, corr, coeff_conv, coeff_reflect, norm_mul, Complex.norm_conj,
    mixedWeight]
  ring

theorem norm_coeff_le_one {x : G → ℝ} (hx : ∀ z, 0 ≤ x z)
    (hs : ∑ z, x z = 1) (χ : AddChar G ℂ) : ‖coeff x χ‖ ≤ 1 := by
  classical
  calc
    _ ≤ ∑ z, ‖(x z : ℂ) * χ z‖ := norm_sum_le _ _
    _ = ∑ z, x z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [norm_mul, χ.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hx z)]
    _ = 1 := hs

/-- Plancherel identification of the squared two-set self-energy. -/
theorem corr_energy (a b : G → ℝ) :
    (∑ χ : AddChar G ℂ, ‖coeff a χ‖ ^ 2 * ‖coeff b χ‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ z, corr a b z ^ 2 := by
  rw [← parseval]
  apply Finset.sum_congr rfl
  intro χ _
  simp [corr, coeff_conv, coeff_reflect, mul_pow]

/-- The peak at zero is bounded by the Fourier mass filtered by the
convolution power. This bound uses no sign assumption on the Fourier phases. -/
theorem peak_le_filtered (n : ℕ) (x a b c : G → ℝ) :
    (Fintype.card G : ℝ) * smooth n x (mixedKernel a b c) 0 ≤
      ∑ χ : AddChar G ℂ, ‖coeff x χ‖ ^ n * mixedWeight a b c χ := by
  classical
  let F := smooth n x (mixedKernel a b c)
  have hnorm : ‖∑ χ : AddChar G ℂ, coeff F χ‖ = |(Fintype.card G : ℝ) * F 0| := by
    rw [inversion_zero]
    change ‖(((Fintype.card G : ℝ) : ℂ) * (F 0 : ℂ))‖ = _
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    (Fintype.card G : ℝ) * F 0 ≤ |(Fintype.card G : ℝ) * F 0| := le_abs_self _
    _ = ‖∑ χ : AddChar G ℂ, coeff F χ‖ := hnorm.symm
    _ ≤ ∑ χ : AddChar G ℂ, ‖coeff F χ‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [show F = smooth n x (mixedKernel a b c) from rfl, coeff_smooth, norm_mul,
        norm_pow, norm_coeff_mixedKernel]

private theorem mixed_mass_le (a b c : G → ℝ) {S : ℝ}
    (hb : (Fintype.card G : ℝ) * ∑ z, corr a b z ^ 2 ≤ 256 * S)
    (hc : (Fintype.card G : ℝ) * ∑ z, corr a c z ^ 2 ≤ 256 * S) :
    ∑ χ : AddChar G ℂ, mixedWeight a b c χ ≤ 256 * S := by
  classical
  rw [← corr_energy] at hb hc
  have hsum :
      ∑ χ, (2 : ℝ) * mixedWeight a b c χ ≤
        ∑ χ, (‖coeff a χ‖ ^ 2 * ‖coeff b χ‖ ^ 2 + ‖coeff a χ‖ ^ 2 * ‖coeff c χ‖ ^ 2) := by
    apply Finset.sum_le_sum
    intro χ _
    have h := mul_nonneg (sq_nonneg ‖coeff a χ‖) (sq_nonneg (‖coeff b χ‖ - ‖coeff c χ‖))
    dsimp [mixedWeight]
    nlinarith only [h]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  linarith

/-- A physical peak and the two sift self-energy bounds force nearly the
full target mass onto the half-spectrum of the smoothing probability. -/
theorem capture_from_filtered (x a b c : G → ℝ) {S : ℝ} (hS : 0 ≤ S)
    (hx : ∀ z, 0 ≤ x z) (hs : ∑ z, x z = 1)
    (hb : (Fintype.card G : ℝ) * ∑ z, corr a b z ^ 2 ≤ 256 * S)
    (hc : (Fintype.card G : ℝ) * ∑ z, corr a c z ^ 2 ≤ 256 * S)
    (hf : (511 / 512 : ℝ) * S ≤
      ∑ χ : AddChar G ℂ, ‖coeff x χ‖ ^ 20 * mixedWeight a b c χ) :
    (255 / 256 : ℝ) * S ≤ ∑ χ ∈ halfSpectrum x, mixedWeight a b c χ := by
  classical
  have hpt (χ : AddChar G ℂ) :
      ‖coeff x χ‖ ^ 20 * mixedWeight a b c χ ≤
        (if χ ∈ halfSpectrum x then mixedWeight a b c χ else 0) +
          (1/2 : ℝ)^20 * mixedWeight a b c χ := by
    have hw : 0 ≤ mixedWeight a b c χ := by unfold mixedWeight; positivity
    by_cases hmem : χ ∈ halfSpectrum x
    · rw [if_pos hmem]
      have hp : ‖coeff x χ‖ ^ 20 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (norm_coeff_le_one hx hs χ)
      have hle := mul_le_mul_of_nonneg_right hp hw
      have hextra : 0 ≤ (1/2 : ℝ)^20 * mixedWeight a b c χ := by positivity
      linarith
    · rw [if_neg hmem, zero_add]
      have hhalf : ‖coeff x χ‖ ≤ (1/2 : ℝ) := by
        simp [halfSpectrum] at hmem
        simpa only [one_div] using le_of_lt hmem
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hhalf 20) hw
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun χ _ => hpt χ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htotal
  have hpart : ∑ χ : AddChar G ℂ, (if χ ∈ halfSpectrum x then mixedWeight a b c χ else 0) =
      ∑ χ ∈ halfSpectrum x, mixedWeight a b c χ := by
    rw [← Finset.sum_filter]
    simp
  rw [hpart] at htotal
  have hmass := mixed_mass_le a b c hb hc
  norm_num at htotal hf ⊢
  linarith

/-- Half-spectrum mass from the symmetric smoother supported on differences
of two sums of twenty samples. The physical kernel uses the b−c orientation. -/
theorem capture_halfSpectrum (x a b c : G → ℝ) {S : ℝ} (hS : 0 ≤ S)
    (hx : ∀ z, 0 ≤ x z) (hs : ∑ z, x z = 1)
    (hb : (Fintype.card G : ℝ) * ∑ z, corr a b z ^ 2 ≤ 256 * S)
    (hc : (Fintype.card G : ℝ) * ∑ z, corr a c z ^ 2 ≤ 256 * S)
    (hpeak : (511 / 512 : ℝ) * S ≤
      (Fintype.card G : ℝ) * smooth 20 (corr x x) (mixedKernel a b c) 0) :
    (255 / 256 : ℝ) * S ≤ ∑ χ ∈ halfSpectrum x, mixedWeight a b c χ := by
  apply capture_from_filtered x a b c hS hx hs hb hc
  apply (hpeak.trans (peak_le_filtered 20 (corr x x) a b c)).trans
  apply Finset.sum_le_sum
  intro χ _
  apply mul_le_mul_of_nonneg_right _ (by unfold mixedWeight; positivity)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [corr, coeff_conv, coeff_reflect, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_coeff_le_one hx hs χ)

end

/-! ## Two possible density increments -/

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- From a lower bound on a mixed Fourier sum, find an actual translate of
one of two prescribed sets with a guaranteed density of A. The second set
only needs to annihilate the retained frequencies where B has large
coefficients. The cutoff t and the first target mass M may be chosen freely. -/
theorem translate_dichotomy (A B C T W : Finset G)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hT : T.Nonempty) (hW : W.Nonempty) (U : Finset (AddChar G ℂ))
    {ν t M H : ℝ} (hν : ν ≤ 1) (ht : 0 ≤ t)
    (hannT : ∀ χ ∈ U, ∀ x ∈ T, ‖χ x - 1‖ ≤ ν)
    (hannW : ∀ χ ∈ U, t ≤ ‖coeff (setPMF B) χ‖ → ∀ x ∈ W, ‖χ x - 1‖ ≤ ν)
    (hmix : H ≤ ∑ χ ∈ U, ‖coeff (setPMF A) χ‖ ^ 2 *
        ‖coeff (setPMF B) χ‖ * ‖coeff (setPMF C) χ‖) :
    (∃ z : G, (A.card : ℝ) / Fintype.card G * (1-ν)^2 * M ≤
      ((T.filter (fun x => z+x ∈ A)).card : ℝ) / T.card) ∨
    (∃ z : G, (A.card : ℝ) / Fintype.card G * (1-ν)^2 * (H-t*M) ≤
      ((W.filter (fun x => z+x ∈ A)).card : ℝ) / W.card) := by
  classical
  let a := fun χ : AddChar G ℂ => ‖coeff (setPMF A) χ‖^2
  let b := fun χ : AddChar G ℂ => ‖coeff (setPMF B) χ‖
  let c := fun χ : AddChar G ℂ => ‖coeff (setPMF C) χ‖
  have hb χ : b χ ≤ 1 := norm_coeff_le_one (setPMF_nonneg B) (sum_setPMF B hB) χ
  have hc χ : c χ ≤ 1 := norm_coeff_le_one (setPMF_nonneg C) (sum_setPMF C hC) χ
  have ha χ : 0 ≤ a χ := sq_nonneg _
  let V := U.filter fun χ => t ≤ b χ
  have hfac : 0 ≤ (A.card : ℝ) / Fintype.card G * (1-ν)^2 := by positivity
  by_cases hbig : M ≤ ∑ χ ∈ U, a χ
  · left
    obtain ⟨z, hz⟩ := exists_translate_density A T hA hT U hν hannT
    exact ⟨z, (mul_le_mul_of_nonneg_left hbig hfac).trans hz⟩
  · right
    have hbound : ∑ χ ∈ U, a χ * b χ * c χ ≤ (∑ χ ∈ V, a χ) + t * ∑ χ ∈ U, a χ := by
      simp only [V, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro χ _
      have hab : 0 ≤ a χ * b χ := mul_nonneg (ha χ) (norm_nonneg _)
      have hdrop : a χ * b χ * c χ ≤ a χ * b χ := by
        simpa using mul_le_mul_of_nonneg_left (hc χ) hab
      by_cases hs : t ≤ b χ
      · simp only [if_pos hs]
        have hu : a χ * b χ ≤ a χ := by
          simpa using mul_le_mul_of_nonneg_left (hb χ) (ha χ)
        exact hdrop.trans (hu.trans (le_add_of_nonneg_right (mul_nonneg ht (ha χ))))
      · simp only [if_neg hs, zero_add]
        exact hdrop.trans (by simpa [mul_comm] using
          mul_le_mul_of_nonneg_left (le_of_not_ge hs) (ha χ))
    have hhigh : H-t*M ≤ ∑ χ ∈ V, a χ := by
      have hu := (le_trans hmix hbound)
      have hw := mul_le_mul_of_nonneg_left (le_of_not_ge hbig) ht
      linarith
    have hann : ∀ χ ∈ V, ∀ x ∈ W, ‖χ x - 1‖ ≤ ν := by
      intro χ hχ
      exact hannW χ (Finset.mem_filter.mp hχ).1 (Finset.mem_filter.mp hχ).2
    obtain ⟨z, hz⟩ := exists_translate_density A W hA hW V hν hann
    exact ⟨z, (mul_le_mul_of_nonneg_left hhigh hfac).trans hz⟩

end

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The two actual translated densities in the spectral increment.  The
physical peak uses the symmetric twenty-fold smoother and b−c difference
kernel.  The Fourier mass thresholds are 4uS and (1−5/1024)S. -/
theorem full_spectral_step (A B C X T W : Finset G)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hX : X.Nonempty) (hT : T.Nonempty) (hW : W.Nonempty)
    {u S ν : ℝ} (hu : 0 < u) (hS : 0 ≤ S) (hν : ν ≤ 1)
    (hannT : ∀ χ ∈ halfSpectrum (setPMF X), ∀ x ∈ T, ‖χ x - 1‖ ≤ ν)
    (hannW : ∀ χ ∈ halfSpectrum (setPMF X),
      1 / (8192 * u) ≤ ‖coeff (setPMF B) χ‖ → ∀ x ∈ W, ‖χ x - 1‖ ≤ ν)
    (hb : (Fintype.card G : ℝ) * ∑ z, corr (setPMF A) (setPMF B) z ^ 2 ≤ 256 * S)
    (hc : (Fintype.card G : ℝ) * ∑ z, corr (setPMF A) (setPMF C) z ^ 2 ≤ 256 * S)
    (hpeak : (511 / 512 : ℝ) * S ≤ (Fintype.card G : ℝ) *
      smooth 20 (corr (setPMF X) (setPMF X))
        (mixedKernel (setPMF A) (setPMF B) (setPMF C)) 0) :
    (∃ z : G, (A.card : ℝ) / Fintype.card G * (1-ν)^2 * (4*u*S) ≤
      ((T.filter (fun x => z+x ∈ A)).card : ℝ) / T.card) ∨
    (∃ z : G, (A.card : ℝ) / Fintype.card G * (1-ν)^2 * ((1-5/1024)*S) ≤
      ((W.filter (fun x => z+x ∈ A)).card : ℝ) / W.card) := by
  have hmass := capture_halfSpectrum (setPMF X) (setPMF A) (setPMF B) (setPMF C)
    hS (setPMF_nonneg X) (sum_setPMF X hX) hb hc hpeak
  obtain ht | hw := translate_dichotomy A B C T W hA hB hC hT hW
    (halfSpectrum (setPMF X)) (M := 4*u*S) hν (by positivity) hannT hannW hmass
  · exact Or.inl ht
  · obtain ⟨z, hz⟩ := hw
    refine Or.inr ⟨z, le_trans ?_ hz⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hcancel : 1 / (8192 * u) * (4*u*S) = S / 2048 := by
      field_simp [ne_of_gt hu]
      ring
    rw [hcancel]
    linarith

end

/-! ## The physical peak from the high set and its almost-periods -/

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- All sums of n differences of elements of X, including the empty sum. -/
def differenceSums (X : Finset G) : ℕ → Set G
  | 0 => {0}
  | n + 1 => {u | ∃ v ∈ X, ∃ w ∈ X, ∃ z ∈ differenceSums X n, u = (v-w)+z}

theorem corr_setPMF_nonneg (X : Finset G) (x : G) :
    0 ≤ corr (setPMF X) (setPMF X) x :=
  conv_nonneg (fun y => setPMF_nonneg X (-y)) (setPMF_nonneg X) x

theorem sum_corr_setPMF (X : Finset G) (hX : X.Nonempty) :
    ∑ y, corr (setPMF X) (setPMF X) y = 1 := by
  have href : ∑ y, reflect (setPMF X) y = 1 :=
    (Equiv.sum_comp (Equiv.neg G) (setPMF X)).trans (sum_setPMF X hX)
  rw [corr, sum_conv, href, sum_setPMF X hX, one_mul]

/-- Every nonzero autocorrelation weight occurs at a genuine difference. -/
theorem difference_of_corr_setPMF_ne_zero (X : Finset G) {y : G}
    (hy : corr (setPMF X) (setPMF X) y ≠ 0) :
    ∃ v ∈ X, ∃ w ∈ X, y = v-w := by
  by_contra h
  apply hy
  unfold corr conv
  apply Finset.sum_eq_zero
  intro t _
  by_cases hw : -t ∈ X
  · by_cases hv : y-t ∈ X
    · exact (h ⟨y-t, hv, -t, hw, by abel⟩).elim
    · simp [setPMF, hv]
  · simp [reflect, setPMF, hw]

/-- Averaging along the symmetric difference walk preserves any lower bound
valid at all the points reachable from the specified base. -/
theorem lower_smooth_of_differenceSums (X : Finset G) (hX : X.Nonempty)
    (n : ℕ) (f : G → ℝ) (base : G) (K : ℝ)
    (h : ∀ y ∈ differenceSums X n, K ≤ f (base-y)) :
    K ≤ smooth n (corr (setPMF X) (setPMF X)) f base := by
  induction n generalizing base with
  | zero =>
    simpa [smooth] using h 0 (by simp [differenceSums])
  | succ n ih =>
    let P := corr (setPMF X) (setPMF X)
    have hp : ∑ y, P y = 1 := sum_corr_setPMF X hX
    calc
      K = (∑ y, P y) * K := by rw [hp, one_mul]
      _ = ∑ y, P y * K := Finset.sum_mul _ _ _
      _ ≤ ∑ y, P y * smooth n P f (base-y) := by
        apply Finset.sum_le_sum
        intro y _
        by_cases hzero : P y = 0
        · simp [hzero]
        · obtain ⟨v, hv, w, hw, hy⟩ := difference_of_corr_setPMF_ne_zero X hzero
          apply mul_le_mul_of_nonneg_left _ (corr_setPMF_nonneg X y)
          apply ih (base-y)
          intro z hz
          have hmem : y+z ∈ differenceSums X (n+1) :=
            ⟨v, hv, w, hw, z, hz, by rw [hy]⟩
          simpa [sub_sub] using h (y+z) hmem
      _ = smooth (n+1) P f base := rfl

end

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The indicator for the reflected high-level set in the convolution. -/
def mark (E : Finset G) (x : G) : ℝ := if x ∈ E then 1 else 0

/-- A difference weighted by the marked high-level set contributes to the
actual correlation with at least the specified height. -/
theorem marked_mass_le (A B C E : Finset G) (q : G) (k : ℝ)
    (hlev : ∀ y ∈ E, k ≤ (Fintype.card G : ℝ) * corr (setPMF A) (setPMF A) y) :
    k * conv (mark E) (corr (setPMF C) (setPMF B)) q ≤
      (Fintype.card G : ℝ) * mixedKernel (setPMF A) (setPMF B) (setPMF C) q := by
  classical
  let a := setPMF A
  let D := corr (setPMF C) (setPMF B)
  have ha (y : G) : 0 ≤ corr a a y :=
    conv_nonneg (fun z => setPMF_nonneg A (-z)) (setPMF_nonneg A) y
  have hd (y : G) : 0 ≤ D y :=
    conv_nonneg (fun z => setPMF_nonneg C (-z)) (setPMF_nonneg B) y
  change k * (∑ y, mark E y * D (q-y)) ≤ (Fintype.card G : ℝ) * ∑ y, corr a a y * D (q-y)
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have hy : k * mark E y ≤ (Fintype.card G : ℝ) * corr a a y := by
    by_cases h : y ∈ E
    · simpa [mark, h, a] using hlev y h
    · simpa [mark, h] using mul_nonneg (show (0 : ℝ) ≤ Fintype.card G by positivity) (ha y)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hy (hd (q-y))

end

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A high set of differences with the prescribed almost-periods supplies
the peak used by the Fourier argument, with the manuscript's constants. -/
theorem peak_of_almost_periods (A B C X E : Finset G) (hX : X.Nonempty)
    {S : ℝ} (hS : 0 ≤ S)
    (hlev : ∀ y ∈ E, (1-1/1024)*S ≤ (Fintype.card G : ℝ) * corr (setPMF A) (setPMF A) y)
    (hbase : 1-1/4096 ≤ conv (mark E) (corr (setPMF C) (setPMF B)) 0)
    (hperiod : ∀ y ∈ differenceSums X 20,
      |conv (mark E) (corr (setPMF C) (setPMF B)) (0-y) -
       conv (mark E) (corr (setPMF C) (setPMF B)) 0| ≤ 1/4096) :
    (511/512 : ℝ)*S ≤ (Fintype.card G : ℝ) * smooth 20 (corr (setPMF X) (setPMF X))
      (mixedKernel (setPMF A) (setPMF B) (setPMF C)) 0 := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [mul_comm (Fintype.card G : ℝ), ← div_le_iff₀ hn]
  apply lower_smooth_of_differenceSums X hX
  intro y hy
  rw [div_le_iff₀ hn, mul_comm _ (Fintype.card G : ℝ)]
  have hp := (abs_le.mp (hperiod y hy)).1
  have hprob : 1-1/2048 ≤ conv (mark E) (corr (setPMF C) (setPMF B)) (0-y) := by
    linarith
  calc
    _ ≤ ((1-1/1024)*S) * (1-1/2048) := by linarith
    _ ≤ ((1-1/1024)*S) * conv (mark E) (corr (setPMF C) (setPMF B)) (0-y) :=
      mul_le_mul_of_nonneg_left hprob (mul_nonneg (by norm_num) hS)
    _ ≤ _ := marked_mass_le A B C E (0-y) _ hlev

/-- Finite-group density increment from the level set, physical energy
bounds, almost-periods and annihilation on the two candidate translates. -/
theorem increment_of_almost_periods (A B C X E T W : Finset G)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hX : X.Nonempty) (hT : T.Nonempty) (hW : W.Nonempty)
    {u S ν : ℝ} (hu : 0 < u) (hS : 0 ≤ S) (hν : ν ≤ 1)
    (hlev : ∀ y ∈ E, (1-1/1024)*S ≤ (Fintype.card G : ℝ) * corr (setPMF A) (setPMF A) y)
    (hbase : 1-1/4096 ≤ conv (mark E) (corr (setPMF C) (setPMF B)) 0)
    (hperiod : ∀ y ∈ differenceSums X 20,
      |conv (mark E) (corr (setPMF C) (setPMF B)) (0-y) -
       conv (mark E) (corr (setPMF C) (setPMF B)) 0| ≤ 1/4096)
    (hb : (Fintype.card G : ℝ) * ∑ z, corr (setPMF A) (setPMF B) z ^ 2 ≤ 256 * S)
    (hc : (Fintype.card G : ℝ) * ∑ z, corr (setPMF A) (setPMF C) z ^ 2 ≤ 256 * S)
    (hannT : ∀ χ ∈ halfSpectrum (setPMF X), ∀ x ∈ T, ‖χ x - 1‖ ≤ ν)
    (hannW : ∀ χ ∈ halfSpectrum (setPMF X),
      1 / (8192 * u) ≤ ‖coeff (setPMF B) χ‖ → ∀ x ∈ W, ‖χ x - 1‖ ≤ ν) :
    (∃ z : G, (A.card : ℝ) / Fintype.card G * (1-ν)^2 * (4*u*S) ≤
      ((T.filter (fun x => z+x ∈ A)).card : ℝ) / T.card) ∨
    (∃ z : G, (A.card : ℝ) / Fintype.card G * (1-ν)^2 * ((1-5/1024)*S) ≤
      ((W.filter (fun x => z+x ∈ A)).card : ℝ) / W.card) :=
  full_spectral_step A B C X T W hA hB hC hX hT hW hu hS hν hannT hannW hb hc
    (peak_of_almost_periods A B C X E hX hS hlev hbase hperiod)

end

end Erdos142.Fourier
end

#print axioms Erdos142.Fourier.parseval
#print axioms Erdos142.Fourier.capture_halfSpectrum
#print axioms Erdos142.Fourier.exists_translate_density
#print axioms Erdos142.Fourier.full_spectral_step
#print axioms Erdos142.Fourier.peak_of_almost_periods
#print axioms Erdos142.Fourier.increment_of_almost_periods
